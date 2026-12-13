/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Complex.Circle
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Algebra.Star.Unitary
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Topology.IsLocalHomeomorph
import InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid
import InfoGeometry.Categorical.PartialIsometryGroupoid
import InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle

/-!
# Renault W* & C* Cartan Pairs, Normalizer Inverse Semigroups & Weyl Twists (`G3b`)

This module formalizes the Cartan pair and Weyl groupoid/twist layer (`G3b`):
1. Abelianness, C*-MASA, W*-MASA (`M ∩ A' = A`), and faithful / normal
   conditional expectations `E : B → A` / `E : M → A`.
2. Normalizers `N_B(A)`, partial-isometry normalizers `PIN_M(A)` forming an
   inverse semigroup (`pin_mul` and inverse-semigroup laws proved from
   abelianness of `A`), `OpenPartialHomeomorph` pseudogroups, and the
   groupoid of germs `CategoryTheory.Groupoid (GermObj P)`.
3. `WStarCartanPair`, `CStarCartanPair`, and `NonUnitalCStarCartanPair`.
4. Hausdorff étale essentially principal groupoids (`EtaleHausdorffGroupoid`),
   central circle extensions (`CentralCircleTwist` with fiber transitivity and
   2-cocycle extraction from normalized sections), `WeylGroupoidTwist`, and
   reconstruction contracts (`CStarCartanReconstructionContract`,
   `WStarCartanReconstructionContract`).
5. Explicit `Matrix (Fin 2) (Fin 2) ℂ` and `EuclideanSpace ℂ (Fin 2)` witnesses
   for T16 noncommutativity (`E₀₁ * E₁₀ ≠ E₁₀ * E₀₁`), pair-dependence of
   Cartan structure (`diagSubalgebra` vs. `flipSubalgebra` on the same
   `M₂(ℂ)`), non-MASA (`ℂ • 1`), and singular-MASA non-regularity.
6. Separation witnesses distinguishing `G3b` from `StarProjectionUnitaryActionGroupoid`
   (`G1`), `PartialIsometryGroupoid` (`G2`), and nontrivial-isotropy discrete
   groupoids (`Chakraborty 2410.15147`).
-/

set_option autoImplicit false

noncomputable section

namespace InfoGeometry.OperatorAlgebra.CartanWeylGroupoid

open scoped Classical ComplexInnerProductSpace Pointwise

/-! =========================================================================
    1. Abelianness, MASA Predicates & Faithful Conditional Expectations
    ========================================================================= -/

section SubalgebrasAndExpectations

/-- A `*`-subalgebra `A ⊆ B` is abelian if all elements pairwise commute. -/
def IsAbelianStarSubalgebra {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, a * b = b * a

/-- A `*`-subalgebra `A ⊆ B` is a MASA in `B` if it is abelian and equals its
relative commutant `A' ∩ B = A`. -/
def IsCStarMASA {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : Prop :=
  IsAbelianStarSubalgebra A ∧ ∀ x : B, (∀ a ∈ A, a * x = x * a) → x ∈ A

theorem isCStarMASA_iff_centralizer_eq {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) :
    IsCStarMASA A ↔ IsAbelianStarSubalgebra A ∧ StarSubalgebra.centralizer ℂ (A : Set B) = A := by
  constructor
  · rintro ⟨hAb, hMax⟩
    refine ⟨hAb, le_antisymm ?_ ?_⟩
    · intro x hx
      rw [StarSubalgebra.mem_centralizer_iff] at hx
      exact hMax x fun a ha => (hx a ha).1
    · intro x hx
      rw [StarSubalgebra.mem_centralizer_iff]
      intro g hg
      exact ⟨hAb g hg x hx, hAb (star g) (star_mem hg) x hx⟩
  · rintro ⟨hAb, hCent⟩
    refine ⟨hAb, fun x hx => ?_⟩
    rw [← hCent, StarSubalgebra.mem_centralizer_iff]
    intro g hg
    exact ⟨hx g hg, hx (star g) (star_mem hg)⟩

/-- A von Neumann subalgebra `A ≤ M` in `VonNeumannAlgebra H` is a W*-MASA if
`A` is abelian and `A' ∩ M = A`. (Expressed directly via membership because
`VonNeumannAlgebra H` carries `PartialOrder` without `SemilatticeInf`.) -/
def IsWStarMASA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M A : VonNeumannAlgebra H) : Prop :=
  A ≤ M ∧ IsAbelianStarSubalgebra A.toStarSubalgebra ∧
    ∀ x : H →L[ℂ] H, x ∈ M → x ∈ A.commutant → x ∈ A

theorem isWStarMASA_iff_inter_commutant_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M A : VonNeumannAlgebra H) :
    IsWStarMASA M A ↔
      A ≤ M ∧ IsAbelianStarSubalgebra A.toStarSubalgebra ∧
        ((A.commutant : Set (H →L[ℂ] H)) ∩ (M : Set (H →L[ℂ] H)) = (A : Set (H →L[ℂ] H))) := by
  constructor
  · rintro ⟨hle, hAb, hMax⟩
    refine ⟨hle, hAb, Set.Subset.antisymm ?_ ?_⟩
    · rintro x ⟨hxC, hxM⟩
      exact hMax x hxM hxC
    · intro x hxA
      refine ⟨?_, hle hxA⟩
      rw [SetLike.mem_coe, VonNeumannAlgebra.mem_commutant_iff]
      intro g hgA
      exact hAb g hgA x hxA
  · rintro ⟨hle, hAb, hEq⟩
    refine ⟨hle, hAb, fun x hxM hxC => ?_⟩
    have hx : x ∈ (A.commutant : Set (H →L[ℂ] H)) ∩ (M : Set (H →L[ℂ] H)) := ⟨hxC, hxM⟩
    rw [hEq] at hx
    exact hx

/-- A faithful `ℂ`-linear unital `A`-bimodule conditional expectation `E : B → A`
onto a `*`-subalgebra `A ⊆ B`. -/
def FaithfulConditionalExpectation (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : Type _ :=
  { toLinearMap : B →ₗ[ℂ] A //
    toLinearMap 1 = 1 ∧
    (∀ x : B, toLinearMap (star x) = star (toLinearMap x)) ∧
    (∀ a : A, toLinearMap (a : B) = a) ∧
    (∀ (a : A) (x : B), toLinearMap ((a : B) * x) = a * toLinearMap x) ∧
    (∀ (x : B) (a : A), toLinearMap (x * (a : B)) = toLinearMap x * a) ∧
    (∀ x : B, toLinearMap (star x * x) = 0 → x = 0) }

namespace FaithfulConditionalExpectation

def toLinearMap {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) : B →ₗ[ℂ] A :=
  E.1

theorem map_one {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) : E.toLinearMap 1 = 1 :=
  E.2.1

theorem map_star {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) (x : B) :
    E.toLinearMap (star x) = star (E.toLinearMap x) :=
  E.2.2.1 x

theorem map_subalgebra {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) (a : A) :
    E.toLinearMap (a : B) = a :=
  E.2.2.2.1 a

theorem bimodule_left {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) (a : A) (x : B) :
    E.toLinearMap ((a : B) * x) = a * E.toLinearMap x :=
  E.2.2.2.2.1 a x

theorem bimodule_right {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) (x : B) (a : A) :
    E.toLinearMap (x * (a : B)) = E.toLinearMap x * a :=
  E.2.2.2.2.2.1 x a

theorem faithful {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) (x : B) :
    E.toLinearMap (star x * x) = 0 → x = 0 :=
  E.2.2.2.2.2.2 x

def mk {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (toLinearMap : B →ₗ[ℂ] A)
    (map_one : toLinearMap 1 = 1)
    (map_star : ∀ x : B, toLinearMap (star x) = star (toLinearMap x))
    (map_subalgebra : ∀ a : A, toLinearMap (a : B) = a)
    (bimodule_left : ∀ (a : A) (x : B), toLinearMap ((a : B) * x) = a * toLinearMap x)
    (bimodule_right : ∀ (x : B) (a : A), toLinearMap (x * (a : B)) = toLinearMap x * a)
    (faithful : ∀ x : B, toLinearMap (star x * x) = 0 → x = 0) :
    FaithfulConditionalExpectation B A :=
  ⟨toLinearMap, map_one, map_star, map_subalgebra, bimodule_left, bimodule_right, faithful⟩

end FaithfulConditionalExpectation

theorem condExp_idempotent {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) (x : B) :
    E.toLinearMap (E.toLinearMap x : B) = E.toLinearMap x :=
  E.map_subalgebra (E.toLinearMap x)

theorem condExp_bimodule {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A)
    (a b : A) (x : B) :
    E.toLinearMap ((a : B) * x * (b : B)) = a * E.toLinearMap x * b := by
  rw [E.bimodule_right, E.bimodule_left]

theorem condExp_injective_on_subalgebra {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (E : FaithfulConditionalExpectation B A) :
    Function.Injective (fun a : A => E.toLinearMap (a : B)) := by
  intro a b hab
  simpa [E.map_subalgebra] using hab

/-- A faithful normal conditional expectation `E : M → A` onto a von Neumann
subalgebra `A ≤ M` inside `B(H)`, preserving positivity and weak operator
topology (WOT) sequential limits. -/
def WStarNormalConditionalExpectation {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (M A : VonNeumannAlgebra H) (hAM : A ≤ M) : Type _ :=
  { toLinearMap : M.toStarSubalgebra →ₗ[ℂ] A.toStarSubalgebra //
    toLinearMap 1 = 1 ∧
    (∀ x : M.toStarSubalgebra, toLinearMap (star x) = star (toLinearMap x)) ∧
    (∀ a : A.toStarSubalgebra, toLinearMap ⟨(a : H →L[ℂ] H), hAM a.2⟩ = a) ∧
    (∀ (a : A.toStarSubalgebra) (x : M.toStarSubalgebra),
      toLinearMap (⟨(a : H →L[ℂ] H), hAM a.2⟩ * x) = a * toLinearMap x) ∧
    (∀ (x : M.toStarSubalgebra) (a : A.toStarSubalgebra),
      toLinearMap (x * ⟨(a : H →L[ℂ] H), hAM a.2⟩) = toLinearMap x * a) ∧
    (∀ x : M.toStarSubalgebra, toLinearMap (star x * x) = 0 → x = 0) ∧
    (∀ x : M.toStarSubalgebra,
      (x : H →L[ℂ] H).IsPositive → ((toLinearMap x : H →L[ℂ] H)).IsPositive) ∧
    (∀ (x : ℕ → M.toStarSubalgebra) (u : M.toStarSubalgebra),
      (∀ ξ η : H, Filter.Tendsto (fun i => inner ℂ ξ ((x i : H →L[ℂ] H) η))
        Filter.atTop (nhds (inner ℂ ξ ((u : H →L[ℂ] H) η)))) →
      ∀ ξ η : H, Filter.Tendsto (fun i => inner ℂ ξ ((toLinearMap (x i) : H →L[ℂ] H) η))
        Filter.atTop (nhds (inner ℂ ξ ((toLinearMap u : H →L[ℂ] H) η)))) }

namespace WStarNormalConditionalExpectation

def toLinearMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {hAM : A ≤ M} (E : WStarNormalConditionalExpectation M A hAM) :
    M.toStarSubalgebra →ₗ[ℂ] A.toStarSubalgebra :=
  E.1

theorem map_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM) :
    E.toLinearMap 1 = 1 :=
  E.2.1

theorem map_star {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (x : M.toStarSubalgebra) :
    E.toLinearMap (star x) = star (E.toLinearMap x) :=
  E.2.2.1 x

theorem map_subalgebra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (a : A.toStarSubalgebra) :
    E.toLinearMap ⟨(a : H →L[ℂ] H), leAM a.2⟩ = a :=
  E.2.2.2.1 a

theorem bimodule_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (a : A.toStarSubalgebra) (x : M.toStarSubalgebra) :
    E.toLinearMap (⟨(a : H →L[ℂ] H), leAM a.2⟩ * x) = a * E.toLinearMap x :=
  E.2.2.2.2.1 a x

theorem bimodule_right {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (x : M.toStarSubalgebra) (a : A.toStarSubalgebra) :
    E.toLinearMap (x * ⟨(a : H →L[ℂ] H), leAM a.2⟩) = E.toLinearMap x * a :=
  E.2.2.2.2.2.1 x a

theorem faithful {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (x : M.toStarSubalgebra) :
    E.toLinearMap (star x * x) = 0 → x = 0 :=
  E.2.2.2.2.2.2.1 x

theorem map_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (x : M.toStarSubalgebra) :
    (x : H →L[ℂ] H).IsPositive → ((E.toLinearMap x : H →L[ℂ] H)).IsPositive :=
  E.2.2.2.2.2.2.2.1 x

theorem normal_wot_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {leAM : A ≤ M} (E : WStarNormalConditionalExpectation M A leAM)
    (x : ℕ → M.toStarSubalgebra) (u : M.toStarSubalgebra) :
    (∀ ξ η : H, Filter.Tendsto (fun i => inner ℂ ξ ((x i : H →L[ℂ] H) η))
      Filter.atTop (nhds (inner ℂ ξ ((u : H →L[ℂ] H) η)))) →
    ∀ ξ η : H, Filter.Tendsto (fun i => inner ℂ ξ ((E.toLinearMap (x i) : H →L[ℂ] H) η))
      Filter.atTop (nhds (inner ℂ ξ ((E.toLinearMap u : H →L[ℂ] H) η))) :=
  E.2.2.2.2.2.2.2.2 x u

def mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M A : VonNeumannAlgebra H} {hAM : A ≤ M}
    (toLinearMap : M.toStarSubalgebra →ₗ[ℂ] A.toStarSubalgebra)
    (map_one : toLinearMap 1 = 1)
    (map_star : ∀ x : M.toStarSubalgebra, toLinearMap (star x) = star (toLinearMap x))
    (map_subalgebra : ∀ a : A.toStarSubalgebra, toLinearMap ⟨(a : H →L[ℂ] H), hAM a.2⟩ = a)
    (bimodule_left : ∀ (a : A.toStarSubalgebra) (x : M.toStarSubalgebra),
      toLinearMap (⟨(a : H →L[ℂ] H), hAM a.2⟩ * x) = a * toLinearMap x)
    (bimodule_right : ∀ (x : M.toStarSubalgebra) (a : A.toStarSubalgebra),
      toLinearMap (x * ⟨(a : H →L[ℂ] H), hAM a.2⟩) = toLinearMap x * a)
    (faithful : ∀ x : M.toStarSubalgebra, toLinearMap (star x * x) = 0 → x = 0)
    (map_nonneg : ∀ x : M.toStarSubalgebra,
      (x : H →L[ℂ] H).IsPositive → ((toLinearMap x : H →L[ℂ] H)).IsPositive)
    (normal_wot_seq : ∀ (x : ℕ → M.toStarSubalgebra) (u : M.toStarSubalgebra),
      (∀ ξ η : H, Filter.Tendsto (fun i => inner ℂ ξ ((x i : H →L[ℂ] H) η))
        Filter.atTop (nhds (inner ℂ ξ ((u : H →L[ℂ] H) η)))) →
      ∀ ξ η : H, Filter.Tendsto (fun i => inner ℂ ξ ((toLinearMap (x i) : H →L[ℂ] H) η))
        Filter.atTop (nhds (inner ℂ ξ ((toLinearMap u : H →L[ℂ] H) η)))) :
    WStarNormalConditionalExpectation M A hAM :=
  ⟨toLinearMap, map_one, map_star, map_subalgebra, bimodule_left, bimodule_right,
    faithful, map_nonneg, normal_wot_seq⟩

end WStarNormalConditionalExpectation

end SubalgebrasAndExpectations

/-! =========================================================================
    2. Normalizers, `PIN_M(A)` Inverse Semigroup & `OpenPartialHomeomorph`
       Weyl Pseudogroup / Groupoid of Germs
    ========================================================================= -/

section NormalizersAndPseudogroup

/-- An element `n ∈ B` normalizes a `*`-subalgebra `A ⊆ B` if `n A n* ⊆ A` and
`n* A n ⊆ A`. -/
def IsNormalizer {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (n : B) : Prop :=
  (∀ a ∈ A, n * a * star n ∈ A) ∧ (∀ a ∈ A, star n * a * n ∈ A)

theorem isNormalizer_zero {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : IsNormalizer A 0 := by
  refine ⟨fun a _ => ?_, fun a _ => ?_⟩ <;> simp [zero_mem]

theorem isNormalizer_one {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : IsNormalizer A 1 := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩ <;> simpa using ha

theorem isNormalizer_star {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {n : B} (hn : IsNormalizer A n) :
    IsNormalizer A (star n) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · simpa [star_star] using hn.2 a ha
  · simpa [star_star] using hn.1 a ha

theorem isNormalizer_mul {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {m n : B}
    (hm : IsNormalizer A m) (hn : IsNormalizer A n) :
    IsNormalizer A (m * n) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h1 : (m * n) * a * star (m * n) = m * (n * a * star n) * star m := by
      simp [star_mul, mul_assoc]
    rw [h1]
    exact hm.1 _ (hn.1 a ha)
  · have h2 : star (m * n) * a * (m * n) = star n * (star m * a * m) * n := by
      simp [star_mul, mul_assoc]
    rw [h2]
    exact hn.2 _ (hm.2 a ha)

theorem isNormalizer_of_mem {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {a : B} (ha : a ∈ A) :
    IsNormalizer A a := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · exact mul_mem (mul_mem ha hx) (star_mem ha)
  · exact mul_mem (mul_mem (star_mem ha) hx) ha

theorem isNormalizer_unitary_iff {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (u : unitary B) :
    IsNormalizer A (u : B) ↔
      (∀ a ∈ A, (u : B) * a * star (u : B) ∈ A) ∧
      (∀ a ∈ A, star (u : B) * a * (u : B) ∈ A) :=
  Iff.rfl

/-- Unital `*`-monoid of normalizers `N_B(A)` inside `B`. -/
def CartanNormalizer (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : Type _ :=
  { val : B // IsNormalizer A val }

namespace CartanNormalizer

def val {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (n : CartanNormalizer B A) : B :=
  n.1

theorem normalizer {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (n : CartanNormalizer B A) : IsNormalizer A n.val :=
  n.2

def mk {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (val : B) (normalizer : IsNormalizer A val) :
    CartanNormalizer B A :=
  ⟨val, normalizer⟩

@[ext] theorem ext {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {m n : CartanNormalizer B A} (h : m.val = n.val) : m = n :=
  Subtype.ext h

end CartanNormalizer

instance {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (A : StarSubalgebra ℂ B) :
    Inhabited (CartanNormalizer B A) :=
  ⟨⟨1, isNormalizer_one A⟩⟩

instance {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (A : StarSubalgebra ℂ B) :
    Monoid (CartanNormalizer B A) where
  one := ⟨1, isNormalizer_one A⟩
  mul m n := ⟨m.val * n.val, isNormalizer_mul m.normalizer n.normalizer⟩
  mul_assoc a b c := CartanNormalizer.ext (mul_assoc a.val b.val c.val)
  one_mul a := CartanNormalizer.ext (one_mul a.val)
  mul_one a := CartanNormalizer.ext (mul_one a.val)

instance {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (A : StarSubalgebra ℂ B) :
    Star (CartanNormalizer B A) where
  star n := ⟨star n.val, isNormalizer_star n.normalizer⟩

instance {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (A : StarSubalgebra ℂ B) :
    InvolutiveStar (CartanNormalizer B A) where
  star_involutive n := CartanNormalizer.ext (star_star n.val)

instance {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (A : StarSubalgebra ℂ B) :
    StarMul (CartanNormalizer B A) where
  star_mul a b := CartanNormalizer.ext (star_mul a.val b.val)

def cartanNormalizerOne (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : CartanNormalizer B A := 1

/-- Partial-isometry normalizer `v ∈ PIN_B(A)` (`renault_2403.17621`):
`v` is a partial isometry whose initial and final projections belong to `A`
and which normalizes `A`. -/
def IsPartialIsometryNormalizer {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (v : B) : Prop :=
  v * star v * v = v ∧ star v * v ∈ A ∧ v * star v ∈ A ∧ IsNormalizer A v

theorem pin_zero {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : IsPartialIsometryNormalizer A 0 := by
  refine ⟨by simp, by simp [zero_mem], by simp [zero_mem], isNormalizer_zero A⟩

theorem pin_one {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) : IsPartialIsometryNormalizer A 1 := by
  refine ⟨by simp, by simp [one_mem], by simp [one_mem], isNormalizer_one A⟩

theorem pin_star {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {v : B} (hv : IsPartialIsometryNormalizer A v) :
    IsPartialIsometryNormalizer A (star v) := by
  refine ⟨?_, ?_, ?_, isNormalizer_star hv.2.2.2⟩
  · have hst := congrArg star hv.1
    simpa [star_mul, mul_assoc] using hst
  · simpa [star_star] using hv.2.2.1
  · simpa [star_star] using hv.2.1

theorem isStarProjection_source_of_pin {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {v : B} (hv : IsPartialIsometryNormalizer A v) :
    IsStarProjection (star v * v) := by
  refine ⟨?_, ?_⟩
  · calc
      (star v * v) * (star v * v) = star v * (v * star v * v) := by simp [mul_assoc]
      _ = star v * v := by rw [hv.1]
  · simp [IsSelfAdjoint, star_mul]

theorem isStarProjection_range_of_pin {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {v : B} (hv : IsPartialIsometryNormalizer A v) :
    IsStarProjection (v * star v) := by
  refine ⟨?_, ?_⟩
  · calc
      (v * star v) * (v * star v) = (v * star v * v) * star v := by simp [mul_assoc]
      _ = v * star v := by rw [hv.1]
  · simp [IsSelfAdjoint, star_mul]

/-- Multiplicative closure of `PIN_B(A)` whenever `A` is abelian: the product of two
partial-isometry normalizers is again a partial-isometry normalizer because their
source/range projections lie in `A` and therefore commute. -/
theorem pin_mul {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (hAb : IsAbelianStarSubalgebra A)
    {v w : B} (hv : IsPartialIsometryNormalizer A v) (hw : IsPartialIsometryNormalizer A w) :
    IsPartialIsometryNormalizer A (w * v) := by
  have hcomm : (v * star v) * (star w * w) = (star w * w) * (v * star v) :=
    hAb (v * star v) hv.2.2.1 (star w * w) hw.2.1
  refine ⟨?_, ?_, ?_, isNormalizer_mul hw.2.2.2 hv.2.2.2⟩
  · calc
      (w * v) * star (w * v) * (w * v)
        = w * ((v * star v) * (star w * w)) * v := by simp [star_mul, mul_assoc]
      _ = w * ((star w * w) * (v * star v)) * v := by rw [hcomm]
      _ = (w * star w * w) * (v * star v * v) := by simp [mul_assoc]
      _ = w * v := by rw [hw.1, hv.1]
  · have hsrc : star (w * v) * (w * v) = star v * (star w * w) * v := by
      simp [star_mul, mul_assoc]
    rw [hsrc]
    exact hv.2.2.2.2 _ hw.2.1
  · have hrng : (w * v) * star (w * v) = w * (v * star v) * star w := by
      simp [star_mul, mul_assoc]
    rw [hrng]
    exact hw.2.2.2.1 _ hv.2.2.1

theorem pin_inverseSemigroup_identities {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} (hAb : IsAbelianStarSubalgebra A)
    {v w : B} (hv : IsPartialIsometryNormalizer A v) (hw : IsPartialIsometryNormalizer A w) :
    (v * star v * v = v) ∧
      (star v * v * star v = star v) ∧
      ((v * star v) * (w * star w) = (w * star w) * (v * star v)) :=
  ⟨hv.1, by simpa [star_star] using (pin_star hv).1, hAb _ hv.2.2.1 _ hw.2.2.1⟩

/-- Inverse semigroup `PIN_B(A)` of partial-isometry normalizers of an abelian
`*`-subalgebra `A ⊆ B`. -/
def NormalizerInverseSemigroup (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (_hAb : IsAbelianStarSubalgebra A) : Type _ :=
  { val : B // IsPartialIsometryNormalizer A val }

namespace NormalizerInverseSemigroup

def val {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {hAb : IsAbelianStarSubalgebra A}
    (v : NormalizerInverseSemigroup B A hAb) : B :=
  v.1

theorem pin {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {hAb : IsAbelianStarSubalgebra A}
    (v : NormalizerInverseSemigroup B A hAb) : IsPartialIsometryNormalizer A v.val :=
  v.2

def mk {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {hAb : IsAbelianStarSubalgebra A}
    (val : B) (pin : IsPartialIsometryNormalizer A val) :
    NormalizerInverseSemigroup B A hAb :=
  ⟨val, pin⟩

@[ext] theorem ext {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {A : StarSubalgebra ℂ B} {hAb : IsAbelianStarSubalgebra A}
    {v w : NormalizerInverseSemigroup B A hAb} (h : v.val = w.val) : v = w :=
  Subtype.ext h

end NormalizerInverseSemigroup

section InverseSemigroupOps

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
variable {A : StarSubalgebra ℂ B} {hAb : IsAbelianStarSubalgebra A}

instance : Inhabited (NormalizerInverseSemigroup B A hAb) :=
  ⟨⟨1, pin_one A⟩⟩

instance : Zero (NormalizerInverseSemigroup B A hAb) :=
  ⟨⟨0, pin_zero A⟩⟩

instance : Monoid (NormalizerInverseSemigroup B A hAb) where
  one := ⟨1, pin_one A⟩
  mul w v := ⟨w.val * v.val, pin_mul hAb v.pin w.pin⟩
  mul_assoc a b c := NormalizerInverseSemigroup.ext (mul_assoc a.val b.val c.val)
  one_mul a := NormalizerInverseSemigroup.ext (one_mul a.val)
  mul_one a := NormalizerInverseSemigroup.ext (mul_one a.val)

instance : Star (NormalizerInverseSemigroup B A hAb) where
  star v := ⟨star v.val, pin_star v.pin⟩

instance : InvolutiveStar (NormalizerInverseSemigroup B A hAb) where
  star_involutive v := NormalizerInverseSemigroup.ext (star_star v.val)

instance : StarMul (NormalizerInverseSemigroup B A hAb) where
  star_mul a b := NormalizerInverseSemigroup.ext (star_mul a.val b.val)

theorem NormalizerInverseSemigroup.mul_star_mul (v : NormalizerInverseSemigroup B A hAb) :
    v * star v * v = v :=
  NormalizerInverseSemigroup.ext v.pin.1

theorem NormalizerInverseSemigroup.star_mul_star (v : NormalizerInverseSemigroup B A hAb) :
    star v * v * star v = star v :=
  NormalizerInverseSemigroup.ext (by
    change star v.val * v.val * star v.val = star v.val
    simpa [star_star] using (pin_star v.pin).1)

theorem NormalizerInverseSemigroup.idempotents_commute
    (v w : NormalizerInverseSemigroup B A hAb) :
    (v * star v) * (w * star w) = (w * star w) * (v * star v) :=
  NormalizerInverseSemigroup.ext (hAb _ v.pin.2.2.1 _ w.pin.2.2.1)

end InverseSemigroupOps

def normalizerInverseSemigroupOfAbelian (B : Type*) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    (A : StarSubalgebra ℂ B) (hAb : IsAbelianStarSubalgebra A) :
    NormalizerInverseSemigroup B A hAb := 1

/-- Pseudogroup of local homeomorphisms on a topological space `X`. -/
def PartialHomeoPseudogroup (X : Type*) [TopologicalSpace X] : Type _ :=
  { carrier : Set (OpenPartialHomeomorph X X) //
    OpenPartialHomeomorph.refl X ∈ carrier ∧
    (∀ e ∈ carrier, e.symm ∈ carrier) ∧
    (∀ e₁ ∈ carrier, ∀ e₂ ∈ carrier, e₁.trans e₂ ∈ carrier) ∧
    (∀ (e : OpenPartialHomeomorph X X), e ∈ carrier →
      ∀ U : Set X, ∀ hU : IsOpen U, e.restrOpen U hU ∈ carrier) }

namespace PartialHomeoPseudogroup

def carrier {X : Type*} [TopologicalSpace X] (P : PartialHomeoPseudogroup X) :
    Set (OpenPartialHomeomorph X X) :=
  P.1

theorem refl_mem {X : Type*} [TopologicalSpace X] (P : PartialHomeoPseudogroup X) :
    OpenPartialHomeomorph.refl X ∈ P.carrier :=
  P.2.1

theorem symm_mem {X : Type*} [TopologicalSpace X] (P : PartialHomeoPseudogroup X)
    (e : OpenPartialHomeomorph X X) (he : e ∈ P.carrier) : e.symm ∈ P.carrier :=
  P.2.2.1 e he

theorem trans_mem {X : Type*} [TopologicalSpace X] (P : PartialHomeoPseudogroup X)
    (e₁ : OpenPartialHomeomorph X X) (he₁ : e₁ ∈ P.carrier)
    (e₂ : OpenPartialHomeomorph X X) (he₂ : e₂ ∈ P.carrier) : e₁.trans e₂ ∈ P.carrier :=
  P.2.2.2.1 e₁ he₁ e₂ he₂

theorem restrOpen_mem {X : Type*} [TopologicalSpace X] (P : PartialHomeoPseudogroup X)
    (e : OpenPartialHomeomorph X X) (he : e ∈ P.carrier)
    (U : Set X) (hU : IsOpen U) : e.restrOpen U hU ∈ P.carrier :=
  P.2.2.2.2 e he U hU

def mk {X : Type*} [TopologicalSpace X] (carrier : Set (OpenPartialHomeomorph X X))
    (refl_mem : OpenPartialHomeomorph.refl X ∈ carrier)
    (symm_mem : ∀ e ∈ carrier, e.symm ∈ carrier)
    (trans_mem : ∀ e₁ ∈ carrier, ∀ e₂ ∈ carrier, e₁.trans e₂ ∈ carrier)
    (restrOpen_mem : ∀ (e : OpenPartialHomeomorph X X), e ∈ carrier →
      ∀ U : Set X, ∀ hU : IsOpen U, e.restrOpen U hU ∈ carrier) :
    PartialHomeoPseudogroup X :=
  ⟨carrier, refl_mem, symm_mem, trans_mem, restrOpen_mem⟩

end PartialHomeoPseudogroup

/-- The minimal identity-generated pseudogroup on any topological space `X`. -/
def trivialPseudogroup (X : Type*) [TopologicalSpace X] : PartialHomeoPseudogroup X :=
  PartialHomeoPseudogroup.mk
    {e : OpenPartialHomeomorph X X |
      ∃ U : Set X, IsOpen U ∧ e.source = U ∧ e.target = U ∧ ∀ x ∈ U, e x = x}
    ⟨Set.univ, isOpen_univ, rfl, rfl, fun _ _ => rfl⟩
    (by
      rintro e ⟨U, hU, hs, ht, hid⟩
      refine ⟨U, hU, ?_, ?_, fun x hx => ?_⟩
      · simpa [OpenPartialHomeomorph.symm_source] using ht
      · simpa [OpenPartialHomeomorph.symm_target] using hs
      · have hxs : x ∈ e.source := hs.symm ▸ hx
        have h1 : e.symm (e x) = x := e.left_inv hxs
        rwa [hid x hx] at h1)
    (by
      rintro e₁ ⟨U₁, hU₁, hs₁, ht₁, hid₁⟩ e₂ ⟨U₂, hU₂, hs₂, ht₂, hid₂⟩
      refine ⟨U₁ ∩ U₂, hU₁.inter hU₂, ?_, ?_, ?_⟩
      · ext x
        simp only [OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, hs₁, hs₂,
          Set.mem_preimage]
        constructor
        · rintro ⟨hx1, hx2⟩
          rw [hid₁ x hx1] at hx2
          exact ⟨hx1, hx2⟩
        · rintro ⟨hx1, hx2⟩
          refine ⟨hx1, ?_⟩
          rw [hid₁ x hx1]
          exact hx2
      · ext y
        simp only [OpenPartialHomeomorph.trans_target, Set.mem_inter_iff, ht₁, ht₂,
          Set.mem_preimage]
        constructor
        · rintro ⟨hy2, hy1⟩
          have hyU2 : y ∈ U₂ := ht₂ ▸ hy2
          have he2y : e₂.symm y = y := by
            have h := e₂.left_inv (hs₂.symm ▸ hyU2)
            rwa [hid₂ y hyU2] at h
          rw [he2y] at hy1
          exact ⟨hy1, hy2⟩
        · rintro ⟨hy1, hy2⟩
          refine ⟨hy2, ?_⟩
          have he2y : e₂.symm y = y := by
            have h := e₂.left_inv (hs₂.symm ▸ hy2)
            rwa [hid₂ y hy2] at h
          rwa [he2y]
      · intro x ⟨hx1, hx2⟩
        simp only [OpenPartialHomeomorph.trans_apply, hid₁ x hx1, hid₂ x hx2])
    (by
      rintro e ⟨U, hU, hs, ht, hid⟩ V hV
      refine ⟨U ∩ V, hU.inter hV, ?_, ?_, ?_⟩
      · simp [hs]
      · ext y
        rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv]
        simp only [PartialEquiv.restr_target, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨hyT, hyV⟩
          have hyU : y ∈ U := ht ▸ hyT
          have hsy : e.toPartialEquiv.symm y = y := by
            have h := e.left_inv (hs.symm ▸ hyU)
            rwa [hid y hyU] at h
          rw [hsy] at hyV
          exact ⟨hyU, hyV⟩
        · rintro ⟨hyU, hyV⟩
          refine ⟨ht.symm ▸ hyU, ?_⟩
          have hsy : e.toPartialEquiv.symm y = y := by
            have h := e.left_inv (hs.symm ▸ hyU)
            rwa [hid y hyU] at h
          rw [hsy]
          exact hyV
      · intro x ⟨hxU, _⟩
        exact hid x hxU)

instance {X : Type*} [TopologicalSpace X] : Inhabited (PartialHomeoPseudogroup X) :=
  ⟨trivialPseudogroup X⟩

/-- Wrapper type carrying the `CategoryTheory.Groupoid` of germs of a pseudogroup `P`. -/
def GermObj {X : Type*} [TopologicalSpace X] (_P : PartialHomeoPseudogroup X) : Type _ :=
  PLift X

namespace GermObj

def point {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X} (x : GermObj P) : X :=
  x.down

def mk {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X} (point : X) : GermObj P :=
  PLift.up point

@[ext] theorem ext {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (h : x.point = y.point) : x = y := by
  cases x; cases y; exact congrArg PLift.up h

end GermObj

instance {X : Type*} [TopologicalSpace X] [Inhabited X] (P : PartialHomeoPseudogroup X) :
    Inhabited (GermObj P) :=
  ⟨⟨default⟩⟩

/-- Representative of a germ arrow from `x` to `y` in `P`. -/
def GermRep {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    (x y : GermObj P) : Type _ :=
  { homeo : OpenPartialHomeomorph X X //
    homeo ∈ P.carrier ∧ x.point ∈ homeo.source ∧ homeo x.point = y.point }

namespace GermRep

def homeo {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (r : GermRep x y) : OpenPartialHomeomorph X X :=
  r.1

theorem mem {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (r : GermRep x y) : r.homeo ∈ P.carrier :=
  r.2.1

theorem mem_source {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (r : GermRep x y) : x.point ∈ r.homeo.source :=
  r.2.2.1

theorem map_eq {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (r : GermRep x y) : r.homeo x.point = y.point :=
  r.2.2.2

def mk {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (homeo : OpenPartialHomeomorph X X)
    (mem : homeo ∈ P.carrier) (mem_source : x.point ∈ homeo.source)
    (map_eq : homeo x.point = y.point) : GermRep x y :=
  ⟨homeo, mem, mem_source, map_eq⟩

@[simp] theorem homeo_mk {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (homeo : OpenPartialHomeomorph X X)
    (mem : homeo ∈ P.carrier) (mem_source : x.point ∈ homeo.source)
    (map_eq : homeo x.point = y.point) :
    (GermRep.mk homeo mem mem_source map_eq).homeo = homeo :=
  rfl

end GermRep

/-- Constructive `GermRep` inhabitant on `PUnit` (OpenGauss T17 witness). -/
def trivialGermRep :
    @GermRep PUnit _ (trivialPseudogroup PUnit) ⟨()⟩ ⟨()⟩ :=
  GermRep.mk (OpenPartialHomeomorph.refl PUnit) (trivialPseudogroup PUnit).refl_mem
    (Set.mem_univ ()) rfl

/-- Germ equivalence relation: two local homeomorphisms define the same germ at `x`
iff they agree on an open neighborhood of `x`. -/
instance germSetoid {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    (x y : GermObj P) : Setoid (GermRep x y) where
  r g₁ g₂ := ∃ U : Set X, IsOpen U ∧ x.point ∈ U ∧
    U ⊆ g₁.homeo.source ∩ g₂.homeo.source ∧ Set.EqOn g₁.homeo g₂.homeo U
  iseqv :=
    { refl := fun g => ⟨g.homeo.source, g.homeo.open_source, g.mem_source,
        Set.subset_inter Set.Subset.rfl Set.Subset.rfl, fun _ _ => rfl⟩
      symm := fun ⟨U, hU, hxU, hsub, heq⟩ =>
        ⟨U, hU, hxU, fun _ hz => ⟨(hsub hz).2, (hsub hz).1⟩, heq.symm⟩
      trans := fun ⟨U₁, hU₁, hx₁, hsub₁, heq₁⟩ ⟨U₂, hU₂, hx₂, hsub₂, heq₂⟩ =>
        ⟨U₁ ∩ U₂, hU₁.inter hU₂, ⟨hx₁, hx₂⟩,
          fun _ hz => ⟨(hsub₁ hz.1).1, (hsub₂ hz.2).2⟩,
          fun _ hz => (heq₁ hz.1).trans (heq₂ hz.2)⟩ }

def GermHom {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    (x y : GermObj P) : Type _ :=
  Quotient (germSetoid x y)

def germId {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    (x : GermObj P) : GermHom x x :=
  Quotient.mk' (GermRep.mk (OpenPartialHomeomorph.refl X) P.refl_mem (Set.mem_univ x.point) rfl)

def germComp {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y z : GermObj P} (f : GermHom x y) (g : GermHom y z) : GermHom x z :=
  Quotient.liftOn₂ f g
    (fun r₁ r₂ => Quotient.mk'
      (GermRep.mk
        (r₁.homeo.trans r₂.homeo)
        (P.trans_mem r₁.homeo r₁.mem r₂.homeo r₂.mem)
        (by
          refine ⟨r₁.mem_source, ?_⟩
          change r₁.homeo x.point ∈ r₂.homeo.source
          rw [r₁.map_eq]
          exact r₂.mem_source)
        (by simp [OpenPartialHomeomorph.trans_apply, r₁.map_eq, r₂.map_eq])))
    (by
      intro a₁ a₂ b₁ b₂ ⟨U, hU, hxU, hsubU, heqU⟩ ⟨V, hV, hyV, hsubV, heqV⟩
      apply Quotient.sound
      let W : Set X := U ∩ (a₁.homeo.source ∩ a₁.homeo ⁻¹' V)
      refine ⟨W, hU.inter (a₁.homeo.isOpen_inter_preimage hV),
        ⟨hxU, a₁.mem_source, by simpa [a₁.map_eq] using hyV⟩, ?_, ?_⟩
      · intro w ⟨hwU, hwa1, hwa1V⟩
        have hwa2 : w ∈ b₁.homeo.source := (hsubU hwU).2
        have hwa1V' : a₁.homeo w ∈ V := hwa1V
        have hb1_eq : b₁.homeo w = a₁.homeo w := (heqU hwU).symm
        refine ⟨⟨hwa1, ?_⟩, ⟨hwa2, ?_⟩⟩
        · change a₁.homeo w ∈ a₂.homeo.source
          exact (hsubV hwa1V').1
        · change b₁.homeo w ∈ b₂.homeo.source
          rw [hb1_eq]
          exact (hsubV hwa1V').2
      · intro w ⟨hwU, _, hwa1V⟩
        have hwb1V : b₁.homeo w ∈ V := by
          simpa [(heqU hwU).symm] using (hwa1V : a₁.homeo w ∈ V)
        change (a₁.homeo.trans a₂.homeo) w = (b₁.homeo.trans b₂.homeo) w
        simp only [OpenPartialHomeomorph.trans_apply, heqU hwU]
        exact heqV hwb1V)

def germInv {X : Type*} [TopologicalSpace X] {P : PartialHomeoPseudogroup X}
    {x y : GermObj P} (f : GermHom x y) : GermHom y x :=
  Quotient.liftOn f
    (fun r => Quotient.mk'
      (GermRep.mk
        r.homeo.symm
        (P.symm_mem r.homeo r.mem)
        (by
          simpa [OpenPartialHomeomorph.symm_source, r.map_eq] using r.homeo.map_source r.mem_source)
        (by
          have h := r.homeo.left_inv r.mem_source
          simpa [r.map_eq] using h)))
    (by
      intro a₁ a₂ ⟨U, hU, hxU, hsubU, heqU⟩
      apply Quotient.sound
      let V : Set X :=
        (a₁.homeo.target ∩ a₁.homeo.symm ⁻¹' U) ∩
        (a₂.homeo.target ∩ a₂.homeo.symm ⁻¹' U)
      refine ⟨V, (a₁.homeo.isOpen_inter_preimage_symm hU).inter
          (a₂.homeo.isOpen_inter_preimage_symm hU), ?_, ?_, ?_⟩
      · refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · simpa [a₁.map_eq] using a₁.homeo.map_source a₁.mem_source
        · have h1 : a₁.homeo.symm y.point = x.point := by
            rw [← a₁.map_eq]
            exact a₁.homeo.left_inv a₁.mem_source
          change a₁.homeo.symm y.point ∈ U
          rw [h1]
          exact hxU
        · simpa [a₂.map_eq] using a₂.homeo.map_source a₂.mem_source
        · have h2 : a₂.homeo.symm y.point = x.point := by
            rw [← a₂.map_eq]
            exact a₂.homeo.left_inv a₂.mem_source
          change a₂.homeo.symm y.point ∈ U
          rw [h2]
          exact hxU
      · intro z hz
        exact ⟨hz.1.1, hz.2.1⟩
      · intro z ⟨⟨hz1t, hz1U⟩, ⟨_, _⟩⟩
        have h1 : a₁.homeo (a₁.homeo.symm z) = z := a₁.homeo.right_inv hz1t
        have h12 : a₂.homeo (a₁.homeo.symm z) = a₁.homeo (a₁.homeo.symm z) := (heqU hz1U).symm
        have ha1s : a₁.homeo.symm z ∈ a₂.homeo.source := (hsubU hz1U).2
        have h2 : a₂.homeo.symm (a₂.homeo (a₁.homeo.symm z)) = a₁.homeo.symm z :=
          a₂.homeo.left_inv ha1s
        rw [h12, h1] at h2
        exact h2.symm)

instance germGroupoid {X : Type*} [TopologicalSpace X] (P : PartialHomeoPseudogroup X) :
    CategoryTheory.Groupoid (GermObj P) where
  Hom x y := GermHom x y
  id x := germId x
  comp f g := germComp f g
  id_comp f := Quotient.inductionOn f fun r => Quotient.sound
    ⟨r.homeo.source, r.homeo.open_source, r.mem_source,
      fun w hw => ⟨⟨Set.mem_univ w, hw⟩, hw⟩,
      fun w _ => rfl⟩
  comp_id f := Quotient.inductionOn f fun r => Quotient.sound
    ⟨r.homeo.source, r.homeo.open_source, r.mem_source,
      fun w hw => ⟨⟨hw, Set.mem_univ _⟩, hw⟩,
      fun w _ => rfl⟩
  assoc f g h := Quotient.inductionOn₃ f g h fun a b c => Quotient.sound
    ⟨(a.homeo.trans b.homeo).trans c.homeo |>.source,
      ((a.homeo.trans b.homeo).trans c.homeo).open_source,
      ⟨⟨a.mem_source, by change a.homeo _ ∈ b.homeo.source; rw [a.map_eq]; exact b.mem_source⟩,
        by simp [a.map_eq, b.map_eq, c.mem_source]⟩,
      fun w hw => ⟨hw, ⟨hw.1.1, ⟨hw.1.2, hw.2⟩⟩⟩,
      fun w _ => by
        change ((a.homeo.trans b.homeo).trans c.homeo) w = (a.homeo.trans (b.homeo.trans c.homeo)) w
        simp [OpenPartialHomeomorph.trans_apply]⟩
  inv f := germInv f
  inv_comp f := Quotient.inductionOn f fun r => Quotient.sound
    ⟨r.homeo.target, r.homeo.open_target,
      by simpa [r.map_eq] using r.homeo.map_source r.mem_source,
      fun w hw => ⟨⟨hw, r.homeo.map_target hw⟩, Set.mem_univ w⟩,
      fun w hw => by
        simp only [GermRep.homeo_mk, OpenPartialHomeomorph.trans_apply, r.homeo.right_inv hw]
        rfl⟩
  comp_inv f := Quotient.inductionOn f fun r => Quotient.sound
    ⟨r.homeo.source, r.homeo.open_source, r.mem_source,
      fun w hw => ⟨⟨hw, r.homeo.map_source hw⟩, Set.mem_univ w⟩,
      fun w hw => by
        simp only [GermRep.homeo_mk, OpenPartialHomeomorph.trans_apply, r.homeo.left_inv hw]
        rfl⟩

/-- Weyl pseudogroup data associating to each normalizer `n : N_B(A)` a partial
homeomorphism `α_n` on the Gelfand character space `WeakDual.characterSpace ℂ A`
intertwining `n* a n` and `a ∘ α_n`. -/
def WeylPseudogroupData (B : Type*) [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    (_hClosed : IsClosed (A : Set B)) : Type _ :=
  Σ (pseudogroup : PartialHomeoPseudogroup (WeakDual.characterSpace ℂ A)),
    { action : CartanNormalizer B A → OpenPartialHomeomorph (WeakDual.characterSpace ℂ A)
        (WeakDual.characterSpace ℂ A) //
      (∀ n : CartanNormalizer B A, action n ∈ pseudogroup.carrier) ∧
      (action 1 = OpenPartialHomeomorph.refl _) ∧
      (∀ (n : CartanNormalizer B A) (χ : WeakDual.characterSpace ℂ A),
        χ ∈ (action n).source ↔ χ ⟨star n.val * n.val, by
          simpa using n.normalizer.2 1 (one_mem A)⟩ ≠ 0) ∧
      (∀ (n : CartanNormalizer B A) (a : A)
        (χ : WeakDual.characterSpace ℂ A), χ ∈ (action n).source →
        χ ⟨star n.val * a.val * n.val, n.normalizer.2 a.val a.2⟩ =
          (action n χ) a * χ ⟨star n.val * n.val, by
            simpa using n.normalizer.2 1 (one_mem A)⟩) }

namespace WeylPseudogroupData

def pseudogroup {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {closedA : IsClosed (A : Set B)} (W : WeylPseudogroupData B A closedA) :
    PartialHomeoPseudogroup (WeakDual.characterSpace ℂ A) :=
  W.1

def action {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {closedA : IsClosed (A : Set B)} (W : WeylPseudogroupData B A closedA) :
    CartanNormalizer B A → OpenPartialHomeomorph (WeakDual.characterSpace ℂ A)
      (WeakDual.characterSpace ℂ A) :=
  W.2.1

theorem action_mem {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {closedA : IsClosed (A : Set B)} (W : WeylPseudogroupData B A closedA)
    (n : CartanNormalizer B A) : W.action n ∈ W.pseudogroup.carrier :=
  W.2.2.1 n

theorem action_one {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {closedA : IsClosed (A : Set B)} (W : WeylPseudogroupData B A closedA) :
    W.action 1 = OpenPartialHomeomorph.refl _ :=
  W.2.2.2.1

theorem action_dom {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {closedA : IsClosed (A : Set B)} (W : WeylPseudogroupData B A closedA)
    (n : CartanNormalizer B A) (χ : WeakDual.characterSpace ℂ A) :
    χ ∈ (W.action n).source ↔ χ ⟨star n.val * n.val, by
      simpa using n.normalizer.2 1 (one_mem A)⟩ ≠ 0 :=
  W.2.2.2.2.1 n χ

theorem action_intertwine {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {closedA : IsClosed (A : Set B)} (W : WeylPseudogroupData B A closedA)
    (n : CartanNormalizer B A) (a : A)
    (χ : WeakDual.characterSpace ℂ A) (hχ : χ ∈ (W.action n).source) :
    χ ⟨star n.val * a.val * n.val, n.normalizer.2 a.val a.2⟩ =
      (W.action n χ) a * χ ⟨star n.val * n.val, by
        simpa using n.normalizer.2 1 (one_mem A)⟩ :=
  W.2.2.2.2.2 n a χ hχ

def mk {B : Type*} [CStarAlgebra B] {A : StarSubalgebra ℂ B}
    {hClosed : IsClosed (A : Set B)}
    (pseudogroup : PartialHomeoPseudogroup (WeakDual.characterSpace ℂ A))
    (action : CartanNormalizer B A → OpenPartialHomeomorph (WeakDual.characterSpace ℂ A)
      (WeakDual.characterSpace ℂ A))
    (action_mem : ∀ n : CartanNormalizer B A, action n ∈ pseudogroup.carrier)
    (action_one : action 1 = OpenPartialHomeomorph.refl _)
    (action_dom : ∀ (n : CartanNormalizer B A) (χ : WeakDual.characterSpace ℂ A),
      χ ∈ (action n).source ↔ χ ⟨star n.val * n.val, by
        simpa using n.normalizer.2 1 (one_mem A)⟩ ≠ 0)
    (action_intertwine : ∀ (n : CartanNormalizer B A) (a : A)
      (χ : WeakDual.characterSpace ℂ A), χ ∈ (action n).source →
      χ ⟨star n.val * a.val * n.val, n.normalizer.2 a.val a.2⟩ =
        (action n χ) a * χ ⟨star n.val * n.val, by
          simpa using n.normalizer.2 1 (one_mem A)⟩) :
    WeylPseudogroupData B A hClosed :=
  ⟨pseudogroup, action, action_mem, action_one, action_dom, action_intertwine⟩

end WeylPseudogroupData

end NormalizersAndPseudogroup

/-! =========================================================================
    3. `WStarCartanPair`, `CStarCartanPair`, and `NonUnitalCStarCartanPair`
    ========================================================================= -/

section CartanPairs

/-- A Renault (2024) W*-Cartan pair `(M, A)` inside `B(H)`:
`A ≤ M` is a commutative von Neumann subalgebra which is a MASA (`M ∩ A' = A`),
regular (`PIN_M(A)'' = M`), and admits a faithful normal conditional expectation
`E : M → A`. -/
def WStarCartanPair (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] : Type _ :=
  Σ (M : VonNeumannAlgebra H) (A : VonNeumannAlgebra H),
    Σ' (le : A ≤ M) (_condExp : WStarNormalConditionalExpectation M A le),
      IsAbelianStarSubalgebra A.toStarSubalgebra ∧
      IsWStarMASA M A ∧
      Set.centralizer (Set.centralizer
        {v : H →L[ℂ] H | v ∈ M ∧ IsPartialIsometryNormalizer A.toStarSubalgebra v}) =
        (M : Set (H →L[ℂ] H))

namespace WStarCartanPair

def M {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) : VonNeumannAlgebra H :=
  P.1

def A {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) : VonNeumannAlgebra H :=
  P.2.1

theorem le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) : P.A ≤ P.M :=
  P.2.2.1

def condExp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) : WStarNormalConditionalExpectation P.M P.A P.le :=
  P.2.2.2.1

theorem abelian {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) : IsAbelianStarSubalgebra P.A.toStarSubalgebra :=
  P.2.2.2.2.1

theorem masa {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) : IsWStarMASA P.M P.A :=
  P.2.2.2.2.2.1

theorem regular {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (P : WStarCartanPair H) :
    Set.centralizer (Set.centralizer
      {v : H →L[ℂ] H | v ∈ P.M ∧ IsPartialIsometryNormalizer P.A.toStarSubalgebra v}) =
      (P.M : Set (H →L[ℂ] H)) :=
  P.2.2.2.2.2.2

def mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (M A : VonNeumannAlgebra H) (le : A ≤ M)
    (abelian : IsAbelianStarSubalgebra A.toStarSubalgebra)
    (masa : IsWStarMASA M A)
    (regular : Set.centralizer (Set.centralizer
      {v : H →L[ℂ] H | v ∈ M ∧ IsPartialIsometryNormalizer A.toStarSubalgebra v}) =
      (M : Set (H →L[ℂ] H)))
    (condExp : WStarNormalConditionalExpectation M A le) :
    WStarCartanPair H :=
  ⟨M, A, le, condExp, abelian, masa, regular⟩

end WStarCartanPair

/-- A unital Renault (2008) C*-Cartan pair `(B, A)`:
`A ⊆ B` is a closed abelian `*`-subalgebra which is a MASA (`A' ∩ B = A`),
regular (`span N_B(A)` is norm-dense in `B`), and admits a faithful
conditional expectation `E : B → A`. -/
def CStarCartanPair (B : Type*) [CStarAlgebra B] : Type _ :=
  Σ (A : StarSubalgebra ℂ B),
    { _condExp : FaithfulConditionalExpectation B A //
      IsClosed (A : Set B) ∧
      IsAbelianStarSubalgebra A ∧
      IsCStarMASA A ∧
      Dense (Submodule.span ℂ {n : B | IsNormalizer A n} : Set B) }

namespace CStarCartanPair

def A {B : Type*} [CStarAlgebra B] (P : CStarCartanPair B) : StarSubalgebra ℂ B :=
  P.1

def condExp {B : Type*} [CStarAlgebra B] (P : CStarCartanPair B) :
    FaithfulConditionalExpectation B P.A :=
  P.2.1

theorem closed {B : Type*} [CStarAlgebra B] (P : CStarCartanPair B) :
    IsClosed (P.A : Set B) :=
  P.2.2.1

theorem abelian {B : Type*} [CStarAlgebra B] (P : CStarCartanPair B) :
    IsAbelianStarSubalgebra P.A :=
  P.2.2.2.1

theorem masa {B : Type*} [CStarAlgebra B] (P : CStarCartanPair B) :
    IsCStarMASA P.A :=
  P.2.2.2.2.1

theorem regular {B : Type*} [CStarAlgebra B] (P : CStarCartanPair B) :
    Dense (Submodule.span ℂ {n : B | IsNormalizer P.A n} : Set B) :=
  P.2.2.2.2.2

def mk {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    (closed : IsClosed (A : Set B)) (abelian : IsAbelianStarSubalgebra A)
    (masa : IsCStarMASA A)
    (regular : Dense (Submodule.span ℂ {n : B | IsNormalizer A n} : Set B))
    (condExp : FaithfulConditionalExpectation B A) :
    CStarCartanPair B :=
  ⟨A, condExp, closed, abelian, masa, regular⟩

end CStarCartanPair

@[instance_reducible]
def cstarCartan_commCStarAlgebra {B : Type*} [CStarAlgebra B]
    (P : CStarCartanPair B) : CommCStarAlgebra P.A :=
  letI : IsClosed (P.A : Set B) := P.closed
  { StarSubalgebra.cstarAlgebra P.A with
    mul_comm := fun a b => Subtype.ext (P.abelian a.1 a.2 b.1 b.2) }

theorem cstarCartan_has_approximate_unit {B : Type*} [CStarAlgebra B]
    (P : CStarCartanPair B) :
    letI : IsClosed (P.A : Set B) := P.closed
    ∃ (l : Filter P.A), l.IsApproximateUnit ∧
      ∃ (ι : P.A → B), (∀ a : P.A, ι a = a.1) ∧ (Filter.map ι l).IsApproximateUnit :=
  letI : IsClosed (P.A : Set B) := P.closed
  ⟨pure (1 : P.A), Filter.IsApproximateUnit.pure_one P.A, Subtype.val, fun _ => rfl,
    by simpa [Filter.map_pure] using Filter.IsApproximateUnit.pure_one B⟩

/-- Non-unital C*-Cartan pair (`renault_0803.2284` §5) using `NonUnitalStarSubalgebra ℂ B`
and a net/filter `Filter.IsApproximateUnit` inside `A` that remains an approximate
unit of the ambient non-unital C*-algebra `B`. -/
def NonUnitalCStarCartanPair (B : Type*) [NonUnitalCStarAlgebra B] : Type _ :=
  Σ (A : NonUnitalStarSubalgebra ℂ B) (approxUnit : Filter A),
    { condExp : B →ₗ[ℂ] A //
      IsClosed (A : Set B) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      (∀ x : B, (∀ a ∈ A, a * x = x * a) → x ∈ A) ∧
      approxUnit.IsApproximateUnit ∧
      (Filter.map Subtype.val approxUnit).IsApproximateUnit ∧
      Dense (Submodule.span ℂ
        {n : B | (∀ a ∈ A, n * a * star n ∈ A) ∧ (∀ a ∈ A, star n * a * n ∈ A)} : Set B) ∧
      (∀ x : B, condExp (star x) = star (condExp x)) ∧
      (∀ a : A, condExp (a : B) = a) ∧
      (∀ (a : A) (x : B), condExp ((a : B) * x) = a * condExp x) ∧
      (∀ (x : B) (a : A), condExp (x * (a : B)) = condExp x * a) ∧
      (∀ x : B, condExp (star x * x) = 0 → x = 0) }

namespace NonUnitalCStarCartanPair

def A {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    NonUnitalStarSubalgebra ℂ B :=
  P.1

def approxUnit {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    Filter P.A :=
  P.2.1

def condExp {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    B →ₗ[ℂ] P.A :=
  P.2.2.1

theorem closed {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    IsClosed (P.A : Set B) :=
  P.2.2.2.1

theorem abelian {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    ∀ a ∈ P.A, ∀ b ∈ P.A, a * b = b * a :=
  P.2.2.2.2.1

theorem masa {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    ∀ x : B, (∀ a ∈ P.A, a * x = x * a) → x ∈ P.A :=
  P.2.2.2.2.2.1

theorem approxUnit_isApprox {B : Type*} [NonUnitalCStarAlgebra B]
    (P : NonUnitalCStarCartanPair B) : P.approxUnit.IsApproximateUnit :=
  P.2.2.2.2.2.2.1

theorem approxUnit_ambient {B : Type*} [NonUnitalCStarAlgebra B]
    (P : NonUnitalCStarCartanPair B) :
    (Filter.map Subtype.val P.approxUnit).IsApproximateUnit :=
  P.2.2.2.2.2.2.2.1

theorem regular {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B) :
    Dense (Submodule.span ℂ
      {n : B | (∀ a ∈ P.A, n * a * star n ∈ P.A) ∧
        (∀ a ∈ P.A, star n * a * n ∈ P.A)} : Set B) :=
  P.2.2.2.2.2.2.2.2.1

theorem condExp_star {B : Type*} [NonUnitalCStarAlgebra B] (P : NonUnitalCStarCartanPair B)
    (x : B) : P.condExp (star x) = star (P.condExp x) :=
  P.2.2.2.2.2.2.2.2.2.1 x

theorem condExp_subalgebra {B : Type*} [NonUnitalCStarAlgebra B]
    (P : NonUnitalCStarCartanPair B) (a : P.A) : P.condExp (a : B) = a :=
  P.2.2.2.2.2.2.2.2.2.2.1 a

theorem condExp_bimodule_left {B : Type*} [NonUnitalCStarAlgebra B]
    (P : NonUnitalCStarCartanPair B) (a : P.A) (x : B) :
    P.condExp ((a : B) * x) = a * P.condExp x :=
  P.2.2.2.2.2.2.2.2.2.2.2.1 a x

theorem condExp_bimodule_right {B : Type*} [NonUnitalCStarAlgebra B]
    (P : NonUnitalCStarCartanPair B) (x : B) (a : P.A) :
    P.condExp (x * (a : B)) = P.condExp x * a :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.1 x a

theorem condExp_faithful {B : Type*} [NonUnitalCStarAlgebra B]
    (P : NonUnitalCStarCartanPair B) (x : B) :
    P.condExp (star x * x) = 0 → x = 0 :=
  P.2.2.2.2.2.2.2.2.2.2.2.2.2 x

def mk {B : Type*} [NonUnitalCStarAlgebra B]
    (A : NonUnitalStarSubalgebra ℂ B)
    (closed : IsClosed (A : Set B))
    (abelian : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (masa : ∀ x : B, (∀ a ∈ A, a * x = x * a) → x ∈ A)
    (approxUnit : Filter A)
    (approxUnit_isApprox : approxUnit.IsApproximateUnit)
    (approxUnit_ambient : (Filter.map Subtype.val approxUnit).IsApproximateUnit)
    (regular : Dense (Submodule.span ℂ
      {n : B | (∀ a ∈ A, n * a * star n ∈ A) ∧ (∀ a ∈ A, star n * a * n ∈ A)} : Set B))
    (condExp : B →ₗ[ℂ] A)
    (condExp_star : ∀ x : B, condExp (star x) = star (condExp x))
    (condExp_subalgebra : ∀ a : A, condExp (a : B) = a)
    (condExp_bimodule_left : ∀ (a : A) (x : B), condExp ((a : B) * x) = a * condExp x)
    (condExp_bimodule_right : ∀ (x : B) (a : A), condExp (x * (a : B)) = condExp x * a)
    (condExp_faithful : ∀ x : B, condExp (star x * x) = 0 → x = 0) :
    NonUnitalCStarCartanPair B :=
  ⟨A, approxUnit, condExp, closed, abelian, masa, approxUnit_isApprox, approxUnit_ambient,
    regular, condExp_star, condExp_subalgebra, condExp_bimodule_left,
    condExp_bimodule_right, condExp_faithful⟩

end NonUnitalCStarCartanPair

/-- Embed any unital `CStarCartanPair B` into `NonUnitalCStarCartanPair B`. -/
def nonUnitalCartanPairOfUnital {B : Type*} [CStarAlgebra B]
    (P : CStarCartanPair B) : NonUnitalCStarCartanPair B :=
  NonUnitalCStarCartanPair.mk
    P.A.toNonUnitalStarSubalgebra
    P.closed
    P.abelian
    P.masa.2
    (pure (⟨(1 : B), one_mem P.A⟩ : P.A.toNonUnitalStarSubalgebra))
    { tendsto_mul_left := fun m => by
        have hm : m * (⟨(1 : B), one_mem P.A⟩ : P.A.toNonUnitalStarSubalgebra) = m := by
          ext1; exact mul_one m.1
        simpa [hm] using tendsto_pure_nhds
          (m * ·) (⟨(1 : B), one_mem P.A⟩ : P.A.toNonUnitalStarSubalgebra)
      tendsto_mul_right := fun m => by
        have hm : (⟨(1 : B), one_mem P.A⟩ : P.A.toNonUnitalStarSubalgebra) * m = m := by
          ext1; exact one_mul m.1
        simpa [hm] using tendsto_pure_nhds
          (· * m) (⟨(1 : B), one_mem P.A⟩ : P.A.toNonUnitalStarSubalgebra)
      neBot := inferInstance }
    (by simpa [Filter.map_pure] using Filter.IsApproximateUnit.pure_one B)
    P.regular
    { toFun := fun x => ⟨(P.condExp.toLinearMap x : B), (P.condExp.toLinearMap x).2⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp }
    (fun x => by
      ext1
      exact congrArg Subtype.val (P.condExp.map_star x))
    (fun a => by
      ext
      have h := P.condExp.map_subalgebra ⟨a.1, a.2⟩
      simpa using congrArg Subtype.val h)
    (fun a x => by
      ext1
      exact congrArg Subtype.val (P.condExp.bimodule_left ⟨a.1, a.2⟩ x))
    (fun x a => by
      ext1
      exact congrArg Subtype.val (P.condExp.bimodule_right x ⟨a.1, a.2⟩))
    (fun x hx => by
      apply P.condExp.faithful
      ext
      exact congrArg Subtype.val hx)

end CartanPairs

/-! =========================================================================
    4. Topological Étale Groupoid, `CentralCircleTwist`, `WeylGroupoidTwist`,
       and Reconstruction Contracts
    ========================================================================= -/

section TwistsAndReconstruction

open CategoryTheory

/-- Hausdorff étale essentially principal topological groupoid (`renault_0803.2284`). -/
def EtaleHausdorffGroupoid (G : Type*) [CategoryTheory.Groupoid G] : Type _ :=
  Σ (unitTopology : TopologicalSpace G),
    { arrowTopology : TopologicalSpace (Σ x y : G, x ⟶ y) //
      letI := unitTopology
      letI := arrowTopology
      T2Space G ∧
      T2Space (Σ x y : G, x ⟶ y) ∧
      IsLocalHomeomorph (fun γ : (Σ x y : G, x ⟶ y) => γ.1) ∧
      IsLocalHomeomorph (fun γ : (Σ x y : G, x ⟶ y) => γ.2.1) ∧
      Dense {x : G | Subsingleton (x ⟶ x)} }

namespace EtaleHausdorffGroupoid

@[instance_reducible]
def unitTopology {G : Type*} [CategoryTheory.Groupoid G] (E : EtaleHausdorffGroupoid G) :
    TopologicalSpace G :=
  E.1

@[instance_reducible]
def arrowTopology {G : Type*} [CategoryTheory.Groupoid G] (E : EtaleHausdorffGroupoid G) :
    TopologicalSpace (Σ x y : G, x ⟶ y) :=
  E.2.1

theorem unitT2 {G : Type*} [CategoryTheory.Groupoid G] (E : EtaleHausdorffGroupoid G) :
    @T2Space G E.unitTopology :=
  E.2.2.1

theorem arrowT2 {G : Type*} [CategoryTheory.Groupoid G] (E : EtaleHausdorffGroupoid G) :
    @T2Space (Σ x y : G, x ⟶ y) E.arrowTopology :=
  E.2.2.2.1

theorem source_localHomeo {G : Type*} [CategoryTheory.Groupoid G] (E : EtaleHausdorffGroupoid G) :
    @IsLocalHomeomorph (Σ x y : G, x ⟶ y) G E.arrowTopology E.unitTopology
      (fun γ : (Σ x y : G, x ⟶ y) => γ.1) :=
  E.2.2.2.2.1

theorem range_localHomeo {G : Type*} [CategoryTheory.Groupoid G] (E : EtaleHausdorffGroupoid G) :
    @IsLocalHomeomorph (Σ x y : G, x ⟶ y) G E.arrowTopology E.unitTopology
      (fun γ : (Σ x y : G, x ⟶ y) => γ.2.1) :=
  E.2.2.2.2.2.1

theorem essentiallyPrincipal {G : Type*} [CategoryTheory.Groupoid G]
    (E : EtaleHausdorffGroupoid G) :
    @Dense G E.unitTopology {x : G | Subsingleton (x ⟶ x)} :=
  E.2.2.2.2.2.2

def mk {G : Type*} [CategoryTheory.Groupoid G]
    (unitTopology : TopologicalSpace G)
    (unitT2 : @T2Space G unitTopology)
    (arrowTopology : TopologicalSpace (Σ x y : G, x ⟶ y))
    (arrowT2 : @T2Space (Σ x y : G, x ⟶ y) arrowTopology)
    (source_localHomeo : @IsLocalHomeomorph (Σ x y : G, x ⟶ y) G arrowTopology unitTopology
      (fun γ : (Σ x y : G, x ⟶ y) => γ.1))
    (range_localHomeo : @IsLocalHomeomorph (Σ x y : G, x ⟶ y) G arrowTopology unitTopology
      (fun γ : (Σ x y : G, x ⟶ y) => γ.2.1))
    (essentiallyPrincipal : @Dense G unitTopology {x : G | Subsingleton (x ⟶ x)}) :
    EtaleHausdorffGroupoid G :=
  ⟨unitTopology, arrowTopology, unitT2, arrowT2, source_localHomeo, range_localHomeo,
    essentiallyPrincipal⟩

end EtaleHausdorffGroupoid

private lemma discrete_isLocalHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [DiscreteTopology X] [DiscreteTopology Y] (f : X → Y) :
    IsLocalHomeomorph f := by
  intro x
  refine ⟨{ toFun := f
            invFun := fun _ => x
            source := {x}
            target := {f x}
            map_source' := by intro u hu; simp [Set.mem_singleton_iff.mp hu]
            map_target' := by intro v _; rfl
            left_inv' := by intro u hu; exact (Set.mem_singleton_iff.mp hu).symm
            right_inv' := by intro v hv; exact (Set.mem_singleton_iff.mp hv).symm
            open_source := isOpen_discrete _
            open_target := isOpen_discrete _
            continuousOn_toFun := continuous_of_discreteTopology.continuousOn
            continuousOn_invFun := continuous_of_discreteTopology.continuousOn }, Set.mem_singleton x, rfl⟩

/-- Discrete Hausdorff étale essentially principal groupoid on `CategoryTheory.Discrete α`
(constructive witness for OpenGauss T17). -/
def discreteEtaleGroupoid (α : Type*) :
    EtaleHausdorffGroupoid (CategoryTheory.Discrete α) :=
  EtaleHausdorffGroupoid.mk
    ⊥
    (let _ : TopologicalSpace (CategoryTheory.Discrete α) := ⊥
     let _ : DiscreteTopology (CategoryTheory.Discrete α) := ⟨rfl⟩
     DiscreteTopology.toT2Space)
    ⊥
    (let _ : TopologicalSpace (Σ x y : CategoryTheory.Discrete α, x ⟶ y) := ⊥
     let _ : DiscreteTopology (Σ x y : CategoryTheory.Discrete α, x ⟶ y) := ⟨rfl⟩
     DiscreteTopology.toT2Space)
    (let _ : TopologicalSpace (CategoryTheory.Discrete α) := ⊥
     let _ : TopologicalSpace (Σ x y : CategoryTheory.Discrete α, x ⟶ y) := ⊥
     let _ : DiscreteTopology (CategoryTheory.Discrete α) := ⟨rfl⟩
     let _ : DiscreteTopology (Σ x y : CategoryTheory.Discrete α, x ⟶ y) := ⟨rfl⟩
     discrete_isLocalHomeomorph fun γ : (Σ x y : CategoryTheory.Discrete α, x ⟶ y) => γ.1)
    (let _ : TopologicalSpace (CategoryTheory.Discrete α) := ⊥
     let _ : TopologicalSpace (Σ x y : CategoryTheory.Discrete α, x ⟶ y) := ⊥
     let _ : DiscreteTopology (CategoryTheory.Discrete α) := ⟨rfl⟩
     let _ : DiscreteTopology (Σ x y : CategoryTheory.Discrete α, x ⟶ y) := ⟨rfl⟩
     discrete_isLocalHomeomorph fun γ : (Σ x y : CategoryTheory.Discrete α, x ⟶ y) => γ.2.1)
    (by
      let _ : TopologicalSpace (CategoryTheory.Discrete α) := ⊥
      have huniv : {x : CategoryTheory.Discrete α | Subsingleton (x ⟶ x)} = Set.univ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact ⟨fun a b => Subsingleton.elim a b⟩
      rw [huniv]
      exact dense_univ)

/-- Wrapper type carrying the extended groupoid `Σ` in a central `Circle`-twist. -/
def TwistObj (G : Type*) : Type _ :=
  PLift G

namespace TwistObj

def base {G : Type*} (x : TwistObj G) : G :=
  x.down

def mk {G : Type*} (base : G) : TwistObj G :=
  PLift.up base

@[ext] theorem ext {G : Type*} {x y : TwistObj G} (h : x.base = y.base) : x = y := by
  cases x; cases y; exact congrArg PLift.up h

end TwistObj

instance {G : Type*} [Inhabited G] : Inhabited (TwistObj G) :=
  ⟨⟨default⟩⟩

/-- Central circle groupoid extension `G^(0) × Circle ↣ Σ ↠ G` (`renault_2403.17621`
Defn. `gpd twist`). -/
def CentralCircleTwist (G : Type*) [CategoryTheory.Groupoid G] : Type _ :=
  Σ (instTwistGroupoid : CategoryTheory.Groupoid.{0} (TwistObj G)),
    letI := instTwistGroupoid
    Σ (proj : TwistObj G ⥤ G)
      (incl : ∀ x : G, Circle →* (TwistObj.mk x ⟶ TwistObj.mk x)),
      Σ' (proj_obj : ∀ x : TwistObj G, proj.obj x = x.base),
        (∀ {x y : G} (f : x ⟶ y),
          ∃ σ : TwistObj.mk x ⟶ TwistObj.mk y,
            proj.map σ = CategoryTheory.eqToHom (proj_obj (TwistObj.mk x)) ≫ f ≫
              CategoryTheory.eqToHom ((proj_obj (TwistObj.mk y)).symm)) ∧
        (∀ x : G, Function.Injective (incl x)) ∧
        (∀ (x : G) (z : Circle),
          proj.map (incl x z) = 𝟙 (proj.obj (TwistObj.mk x))) ∧
        (∀ {x y : G} (z : Circle)
          (σ : TwistObj.mk x ⟶ TwistObj.mk y),
          incl x z ≫ σ = σ ≫ incl y z) ∧
        (∀ (x : G) (σ : TwistObj.mk x ⟶ TwistObj.mk x),
          proj.map σ = 𝟙 (proj.obj (TwistObj.mk x)) →
            ∃ z : Circle, σ = incl x z)

namespace CentralCircleTwist

@[instance_reducible]
def instTwistGroupoid {G : Type*} [CategoryTheory.Groupoid G]
    (T : CentralCircleTwist G) : CategoryTheory.Groupoid.{0} (TwistObj G) :=
  T.1

def proj {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    @CategoryTheory.Functor (TwistObj G) T.instTwistGroupoid.toCategory G _ :=
  T.2.1

def incl {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    letI := T.instTwistGroupoid
    ∀ x : G, Circle →* (TwistObj.mk x ⟶ TwistObj.mk x) :=
  T.2.2.1

theorem proj_obj {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G)
    (x : TwistObj G) :
    letI := T.instTwistGroupoid
    T.proj.obj x = x.base :=
  T.2.2.2.1 x

theorem proj_surjective {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    letI := T.instTwistGroupoid
    ∀ {x y : G} (f : x ⟶ y),
      ∃ σ : TwistObj.mk x ⟶ TwistObj.mk y,
        T.proj.map σ = CategoryTheory.eqToHom (T.proj_obj (TwistObj.mk x)) ≫ f ≫
          CategoryTheory.eqToHom ((T.proj_obj (TwistObj.mk y)).symm) :=
  T.2.2.2.2.1

theorem incl_injective {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    ∀ x : G, Function.Injective (T.incl x) :=
  T.2.2.2.2.2.1

theorem proj_incl {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    letI := T.instTwistGroupoid
    ∀ (x : G) (z : Circle),
      T.proj.map (T.incl x z) = 𝟙 (T.proj.obj (TwistObj.mk x)) :=
  T.2.2.2.2.2.2.1

theorem central {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    letI := T.instTwistGroupoid
    ∀ {x y : G} (z : Circle)
      (σ : TwistObj.mk x ⟶ TwistObj.mk y),
      T.incl x z ≫ σ = σ ≫ T.incl y z :=
  T.2.2.2.2.2.2.2.1

theorem exact_kernel {G : Type*} [CategoryTheory.Groupoid G] (T : CentralCircleTwist G) :
    letI := T.instTwistGroupoid
    ∀ (x : G) (σ : TwistObj.mk x ⟶ TwistObj.mk x),
      T.proj.map σ = 𝟙 (T.proj.obj (TwistObj.mk x)) →
        ∃ z : Circle, σ = T.incl x z :=
  T.2.2.2.2.2.2.2.2

def mk {G : Type*} [CategoryTheory.Groupoid G]
    (instTwistGroupoid : CategoryTheory.Groupoid.{0} (TwistObj G))
    (proj : @CategoryTheory.Functor (TwistObj G) instTwistGroupoid.toCategory G _)
    (proj_obj : ∀ x : TwistObj G, proj.obj x = x.base)
    (proj_surjective : letI := instTwistGroupoid; ∀ {x y : G} (f : x ⟶ y),
      ∃ σ : TwistObj.mk x ⟶ TwistObj.mk y,
        proj.map σ = CategoryTheory.eqToHom (proj_obj (TwistObj.mk x)) ≫ f ≫
          CategoryTheory.eqToHom ((proj_obj (TwistObj.mk y)).symm))
    (incl : letI := instTwistGroupoid; ∀ x : G, Circle →* (TwistObj.mk x ⟶ TwistObj.mk x))
    (incl_injective : ∀ x : G, Function.Injective (incl x))
    (proj_incl : letI := instTwistGroupoid; ∀ (x : G) (z : Circle),
      proj.map (incl x z) = 𝟙 (proj.obj (TwistObj.mk x)))
    (central : letI := instTwistGroupoid; ∀ {x y : G} (z : Circle)
      (σ : TwistObj.mk x ⟶ TwistObj.mk y),
      incl x z ≫ σ = σ ≫ incl y z)
    (exact_kernel : letI := instTwistGroupoid; ∀ (x : G)
      (σ : TwistObj.mk x ⟶ TwistObj.mk x),
      proj.map σ = 𝟙 (proj.obj (TwistObj.mk x)) →
        ∃ z : Circle, σ = incl x z) :
    CentralCircleTwist G :=
  ⟨instTwistGroupoid, proj, incl, proj_obj, proj_surjective, incl_injective, proj_incl,
    central, exact_kernel⟩

end CentralCircleTwist

section CentralCircleTwistTheorems

variable {G : Type*} [CategoryTheory.Groupoid G]

/-- Transitivity of the `Circle` action on fibers of `proj : Σ ↠ G`. -/
theorem twist_fiber_transitive (T : CentralCircleTwist G) :
    letI : CategoryTheory.Groupoid (TwistObj G) := T.instTwistGroupoid
    ∀ {x y : G} (σ₁ σ₂ : TwistObj.mk x ⟶ TwistObj.mk y),
      T.proj.map σ₁ = T.proj.map σ₂ →
      ∃ z : Circle, σ₂ = T.incl x z ≫ σ₁ := by
  intro x y σ₁ σ₂ hproj
  let _ : CategoryTheory.Groupoid (TwistObj G) := T.instTwistGroupoid
  let q : TwistObj.mk x ⟶ TwistObj.mk x := σ₂ ≫ CategoryTheory.Groupoid.inv σ₁
  have hq : T.proj.map q = 𝟙 (T.proj.obj (TwistObj.mk x)) := by
    change T.proj.map (σ₂ ≫ CategoryTheory.Groupoid.inv σ₁) = 𝟙 (T.proj.obj (TwistObj.mk x))
    simp only [T.proj.map_comp, CategoryTheory.Groupoid.inv_eq_inv, T.proj.map_inv, hproj,
      CategoryTheory.IsIso.hom_inv_id]
  obtain ⟨z, hz⟩ := T.exact_kernel x q hq
  refine ⟨z, ?_⟩
  calc
    σ₂ = σ₂ ≫ (CategoryTheory.Groupoid.inv σ₁ ≫ σ₁) := by simp
    _ = (σ₂ ≫ CategoryTheory.Groupoid.inv σ₁) ≫ σ₁ := (CategoryTheory.Category.assoc _ _ _).symm
    _ = T.incl x z ≫ σ₁ := by rw [← hz]

/-- Given a normalized section `s : (x ⟶ y) → (⟨x⟩ ⟶ ⟨y⟩)` of a `CentralCircleTwist`,
the coboundary `s f ≫ s g ≫ inv (s (f ≫ g))` defines a `Circle`-valued 2-cocycle. -/
theorem twist_twoCocycle_of_section (T : CentralCircleTwist G) :
    letI : CategoryTheory.Groupoid (TwistObj G) := T.instTwistGroupoid
    ∀ (s : ∀ {x y : G}, (x ⟶ y) → (TwistObj.mk x ⟶ TwistObj.mk y)),
      (∀ {x y : G} (f : x ⟶ y),
        T.proj.map (s f) =
          CategoryTheory.eqToHom (T.proj_obj (TwistObj.mk x)) ≫ f ≫
            CategoryTheory.eqToHom ((T.proj_obj (TwistObj.mk y)).symm)) →
      (∀ x : G, s (𝟙 x) = T.incl x 1) →
      ∃ c : ∀ {x y z : G}, (x ⟶ y) → (y ⟶ z) → Circle,
        (∀ {x y z : G} (f : x ⟶ y) (g : y ⟶ z),
          T.incl x (c f g) = s f ≫ s g ≫ CategoryTheory.Groupoid.inv (s (f ≫ g))) ∧
        (∀ {x y : G} (f : x ⟶ y), c (𝟙 x) f = 1) ∧
        (∀ {x y : G} (f : x ⟶ y), c f (𝟙 y) = 1) ∧
        (∀ {x y z w : G} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
          c f g * c (f ≫ g) h = c f (g ≫ h) * c g h) := by
  intro s hs_proj hs_id
  let _ : CategoryTheory.Groupoid (TwistObj G) := T.instTwistGroupoid
  have hker : ∀ {x y z : G} (f : x ⟶ y) (g : y ⟶ z),
      T.proj.map (s f ≫ s g ≫ CategoryTheory.Groupoid.inv (s (f ≫ g))) =
        𝟙 (T.proj.obj (TwistObj.mk x)) := by
    intro x y z f g
    have hp : ∀ a : G, T.proj.obj (TwistObj.mk a) = a := fun a =>
      T.proj_obj (TwistObj.mk a)
    have hsf : ∀ {a b : G} (k : a ⟶ b),
        T.proj.map (s k) =
          CategoryTheory.eqToHom (hp a) ≫ k ≫ CategoryTheory.eqToHom (hp b).symm :=
      fun k => hs_proj k
    have hfg : T.proj.map (s f) ≫ T.proj.map (s g) = T.proj.map (s (f ≫ g)) := by
      rw [hsf f, hsf g, hsf (f ≫ g)]
      simp only [CategoryTheory.Category.assoc, CategoryTheory.eqToHom_trans_assoc,
        CategoryTheory.eqToHom_refl, CategoryTheory.Category.id_comp]
    rw [T.proj.map_comp, T.proj.map_comp, CategoryTheory.Groupoid.inv_eq_inv, T.proj.map_inv,
      ← CategoryTheory.Category.assoc, hfg, CategoryTheory.IsIso.hom_inv_id]
  let c : ∀ {x y z : G}, (x ⟶ y) → (y ⟶ z) → Circle := fun f g =>
    Classical.choose (T.exact_kernel _ _ (hker f g))
  have hc_spec : ∀ {x y z : G} (f : x ⟶ y) (g : y ⟶ z),
      T.incl x (c f g) = s f ≫ s g ≫ CategoryTheory.Groupoid.inv (s (f ≫ g)) := fun f g =>
    (Classical.choose_spec (T.exact_kernel _ _ (hker f g))).symm
  refine ⟨c, hc_spec, ?_, ?_, ?_⟩
  · intro x y f
    apply T.incl_injective x
    rw [hc_spec, hs_id x, map_one]
    change 𝟙 _ ≫ s f ≫ CategoryTheory.Groupoid.inv (s (𝟙 x ≫ f)) = 𝟙 _
    rw [CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
      CategoryTheory.Groupoid.comp_inv]
  · intro x y f
    apply T.incl_injective x
    rw [hc_spec, hs_id y, map_one, map_one]
    change s f ≫ 𝟙 _ ≫ CategoryTheory.Groupoid.inv (s (f ≫ 𝟙 y)) = 𝟙 _
    rw [CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp,
      CategoryTheory.Groupoid.comp_inv]
  · intro x y z w f g h
    apply T.incl_injective x
    have hmul_comp : ∀ a b : Circle, T.incl x (a * b) = T.incl x a ≫ T.incl x b := by
      intro a b
      rw [map_mul]
      rfl
    rw [hmul_comp, hmul_comp]
    have hc_fg : s f ≫ s g = T.incl x (c f g) ≫ s (f ≫ g) := by
      rw [hc_spec f g]
      simp [CategoryTheory.Category.assoc]
    have hc_fgh1 : s (f ≫ g) ≫ s h = T.incl x (c (f ≫ g) h) ≫ s ((f ≫ g) ≫ h) := by
      rw [hc_spec (f ≫ g) h]
      simp [CategoryTheory.Category.assoc]
    have hc_gh : s g ≫ s h = T.incl y (c g h) ≫ s (g ≫ h) := by
      rw [hc_spec g h]
      simp [CategoryTheory.Category.assoc]
    have hc_fgh2 : s f ≫ s (g ≫ h) = T.incl x (c f (g ≫ h)) ≫ s (f ≫ (g ≫ h)) := by
      rw [hc_spec f (g ≫ h)]
      simp [CategoryTheory.Category.assoc]
    have hLHS : s f ≫ s g ≫ s h =
        (T.incl x (c f g) ≫ T.incl x (c (f ≫ g) h)) ≫ s ((f ≫ g) ≫ h) := by
      calc
        s f ≫ s g ≫ s h = (s f ≫ s g) ≫ s h := (CategoryTheory.Category.assoc _ _ _).symm
        _ = (T.incl x (c f g) ≫ s (f ≫ g)) ≫ s h := by rw [hc_fg]
        _ = T.incl x (c f g) ≫ (s (f ≫ g) ≫ s h) := CategoryTheory.Category.assoc _ _ _
        _ = T.incl x (c f g) ≫ (T.incl x (c (f ≫ g) h) ≫ s ((f ≫ g) ≫ h)) := by rw [hc_fgh1]
        _ = (T.incl x (c f g) ≫ T.incl x (c (f ≫ g) h)) ≫ s ((f ≫ g) ≫ h) :=
              (CategoryTheory.Category.assoc _ _ _).symm
    have hRHS : s f ≫ s g ≫ s h =
        (T.incl x (c f (g ≫ h)) ≫ T.incl x (c g h)) ≫ s (f ≫ (g ≫ h)) := by
      calc
        s f ≫ s g ≫ s h = s f ≫ (T.incl y (c g h) ≫ s (g ≫ h)) := by rw [hc_gh]
        _ = (s f ≫ T.incl y (c g h)) ≫ s (g ≫ h) := (CategoryTheory.Category.assoc _ _ _).symm
        _ = (T.incl x (c g h) ≫ s f) ≫ s (g ≫ h) := by rw [← T.central (c g h) (s f)]
        _ = T.incl x (c g h) ≫ (s f ≫ s (g ≫ h)) := CategoryTheory.Category.assoc _ _ _
        _ = T.incl x (c g h) ≫ (T.incl x (c f (g ≫ h)) ≫ s (f ≫ (g ≫ h))) := by rw [hc_fgh2]
        _ = (T.incl x (c f (g ≫ h)) ≫ T.incl x (c g h)) ≫ s (f ≫ (g ≫ h)) := by
              rw [← CategoryTheory.Category.assoc, ← CategoryTheory.Category.assoc]
              congr 1
              rw [← hmul_comp, ← hmul_comp, mul_comm]
    have hcomp_eq :
        (T.incl x (c f g) ≫ T.incl x (c (f ≫ g) h)) ≫ s (f ≫ g ≫ h) =
        (T.incl x (c f (g ≫ h)) ≫ T.incl x (c g h)) ≫ s (f ≫ g ≫ h) := by
      calc
        _ = s f ≫ s g ≫ s h := by simpa [CategoryTheory.Category.assoc] using hLHS.symm
        _ = _ := hRHS
    have hcancel := congrArg (fun k => k ≫ CategoryTheory.Groupoid.inv (s (f ≫ g ≫ h))) hcomp_eq
    simpa [CategoryTheory.Category.assoc] using hcancel

end CentralCircleTwistTheorems

/-- Trivial central circle twist `G × Circle` over any groupoid `G` (witness for T17). -/
def trivialCentralCircleTwist (G : Type*) [CategoryTheory.Groupoid G] :
    CentralCircleTwist G :=
  let instTwist : CategoryTheory.Groupoid.{0} (TwistObj G) :=
    { Hom := fun x y => (x.base ⟶ y.base) × Circle
      id := fun x => (𝟙 x.base, 1)
      comp := fun f g => (f.1 ≫ g.1, f.2 * g.2)
      id_comp := fun f => Prod.ext (CategoryTheory.Category.id_comp f.1) (one_mul f.2)
      comp_id := fun f => Prod.ext (CategoryTheory.Category.comp_id f.1) (mul_one f.2)
      assoc := fun f g h => Prod.ext (CategoryTheory.Category.assoc f.1 g.1 h.1) (mul_assoc f.2 g.2 h.2)
      inv := fun f => (CategoryTheory.Groupoid.inv f.1, f.2⁻¹)
      inv_comp := fun f => Prod.ext (CategoryTheory.Groupoid.inv_comp f.1) (inv_mul_cancel f.2)
      comp_inv := fun f => Prod.ext (CategoryTheory.Groupoid.comp_inv f.1) (mul_inv_cancel f.2) }
  CentralCircleTwist.mk
    instTwist
    { obj := TwistObj.base
      map := fun f => f.1
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
    (fun _ => rfl)
    (fun f => ⟨(f, 1), by
      change f = CategoryTheory.eqToHom rfl ≫ f ≫ CategoryTheory.eqToHom rfl
      simp⟩)
    (fun x =>
      { toFun := fun z => (𝟙 x, z)
        map_one' := rfl
        map_mul' := fun z₁ z₂ => Prod.ext (by change 𝟙 x = 𝟙 x ≫ 𝟙 x; simp) rfl })
    (fun _ _ _ h => congrArg Prod.snd h)
    (fun _ _ => rfl)
    (fun z σ => Prod.ext
      (by change 𝟙 _ ≫ σ.1 = σ.1 ≫ 𝟙 _; simp)
      (by change z * σ.2 = σ.2 * z; exact mul_comm z σ.2))
    (fun _ σ h => ⟨σ.2, Prod.ext h rfl⟩)

/-- Packaged Weyl groupoid and central circle twist `(G(A), Σ(A))` attached to a
C*-Cartan pair `(B, A)`. -/
def WeylGroupoidTwist (B : Type*) [CStarAlgebra B] (P : CStarCartanPair B) : Type _ :=
  Σ (pseudogroupData : WeylPseudogroupData B P.A P.closed),
    EtaleHausdorffGroupoid (GermObj pseudogroupData.pseudogroup) ×
    CentralCircleTwist (GermObj pseudogroupData.pseudogroup)

namespace WeylGroupoidTwist

def pseudogroupData {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (W : WeylGroupoidTwist B P) : WeylPseudogroupData B P.A P.closed :=
  W.1

def etaleGroupoid {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (W : WeylGroupoidTwist B P) :
    EtaleHausdorffGroupoid (GermObj W.pseudogroupData.pseudogroup) :=
  W.2.1

def twist {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (W : WeylGroupoidTwist B P) :
    CentralCircleTwist (GermObj W.pseudogroupData.pseudogroup) :=
  W.2.2

def mk {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (pseudogroupData : WeylPseudogroupData B P.A P.closed)
    (etaleGroupoid : EtaleHausdorffGroupoid (GermObj pseudogroupData.pseudogroup))
    (twist : CentralCircleTwist (GermObj pseudogroupData.pseudogroup)) :
    WeylGroupoidTwist B P :=
  ⟨pseudogroupData, etaleGroupoid, twist⟩

end WeylGroupoidTwist

private def CStarModelCarrier : Type _ :=
  Σ (B : Type*), CStarAlgebra B

@[reducible] private def CStarModelCarrier.B (S : CStarModelCarrier) : Type _ := S.1

@[instance_reducible, instance] private def CStarModelCarrier.instCStar
    (S : CStarModelCarrier) : CStarAlgebra S.B :=
  S.2

/-- Structured analytic reconstruction contract (`BUCKET 2/3`) for Renault 2008 Thm 5.6:
a C*-Cartan pair `(B, A)` with its Weyl twist `(G(A), Σ(A))` carries a `C*`-algebra
isomorphism onto the twisted groupoid `C*`-algebra sending `P.A` onto the commutative
diagonal `C(X)`. -/
def CStarCartanReconstructionContract (B : Type*) [CStarAlgebra B]
    (P : CStarCartanPair B) : Type _ :=
  Σ (_weylTwist : WeylGroupoidTwist B P)
    (S : CStarModelCarrier)
    (modelDiag : StarSubalgebra ℂ S.B),
    { iso : B ≃⋆ₐ[ℂ] S.B // ∀ a : B, a ∈ P.A ↔ iso a ∈ modelDiag }

namespace CStarCartanReconstructionContract

def weylTwist {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (C : CStarCartanReconstructionContract B P) : WeylGroupoidTwist B P :=
  C.1

@[reducible]
def modelCStar {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (C : CStarCartanReconstructionContract B P) : Type _ :=
  C.2.1.B

@[instance_reducible]
def instCStar {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (C : CStarCartanReconstructionContract B P) : CStarAlgebra C.modelCStar :=
  C.2.1.instCStar

def modelDiag {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (C : CStarCartanReconstructionContract B P) :
    letI := C.instCStar
    StarSubalgebra ℂ C.modelCStar :=
  C.2.2.1

def iso {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (C : CStarCartanReconstructionContract B P) :
    letI := C.instCStar
    B ≃⋆ₐ[ℂ] C.modelCStar := by
  dsimp only [instCStar, modelCStar]
  exact C.2.2.2.1

theorem diag_image {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (C : CStarCartanReconstructionContract B P) (a : B) :
    a ∈ P.A ↔ C.iso a ∈ C.modelDiag := by
  dsimp only [iso, modelDiag, instCStar, modelCStar]
  exact C.2.2.2.2 a

def mk {B : Type*} [CStarAlgebra B] {P : CStarCartanPair B}
    (weylTwist : WeylGroupoidTwist B P)
    (modelCStar : Type*)
    (instCStar : CStarAlgebra modelCStar)
    (modelDiag : letI := instCStar; StarSubalgebra ℂ modelCStar)
    (iso : letI := instCStar; B ≃⋆ₐ[ℂ] modelCStar)
    (diag_image : letI := instCStar; ∀ a : B, a ∈ P.A ↔ iso a ∈ modelDiag) :
    CStarCartanReconstructionContract B P := by
  refine ⟨weylTwist, ⟨modelCStar, instCStar⟩, ?_, ?_, ?_⟩
  · dsimp only [CStarModelCarrier.B, CStarModelCarrier.instCStar]; exact modelDiag
  · dsimp only [CStarModelCarrier.B, CStarModelCarrier.instCStar]; exact iso
  · dsimp only [CStarModelCarrier.B, CStarModelCarrier.instCStar]; exact diag_image

end CStarCartanReconstructionContract

private def WStarHilbertCarrier : Type _ :=
  Σ' (H : Type*) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H), CompleteSpace H

@[reducible] private def WStarHilbertCarrier.H (S : WStarHilbertCarrier) : Type _ := S.1

@[instance_reducible, instance] private def WStarHilbertCarrier.normedGroup
    (S : WStarHilbertCarrier) : NormedAddCommGroup S.H :=
  S.2.1

@[instance_reducible, instance] private def WStarHilbertCarrier.innerSpace
    (S : WStarHilbertCarrier) : InnerProductSpace ℂ S.H :=
  S.2.2.1

private theorem WStarHilbertCarrier.complete (S : WStarHilbertCarrier) :
    CompleteSpace S.H :=
  S.2.2.2

attribute [instance] WStarHilbertCarrier.complete

/-- Structured analytic/measurable reconstruction contract (`BUCKET 2/3`) for
Renault 2024 / Feldman–Moore II Thm 1: a W*-Cartan pair `(M, A)` carries a
`*`-algebra isomorphism onto a twisted measured equivalence relation model `(W*(R, σ), D_R)`
intertwining the Cartan MASAs and conditional expectations. -/
def WStarCartanReconstructionContract {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (P : WStarCartanPair H) : Type _ :=
  Σ (S : WStarHilbertCarrier),
    Σ' (modelM : VonNeumannAlgebra S.H)
       (modelA : VonNeumannAlgebra S.H)
       (iso : P.M.toStarSubalgebra ≃⋆ₐ[ℂ] modelM.toStarSubalgebra),
      modelA ≤ modelM ∧
      (∀ x : P.M.toStarSubalgebra,
        (x : H →L[ℂ] H) ∈ P.A ↔ ((iso x : S.H →L[ℂ] S.H) ∈ modelA))

namespace WStarCartanReconstructionContract

@[reducible]
def modelHilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) : Type _ :=
  C.1.H

@[instance_reducible]
def instNormed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    NormedAddCommGroup C.modelHilbert :=
  C.1.normedGroup

@[instance_reducible]
def instInner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    InnerProductSpace ℂ C.modelHilbert :=
  C.1.innerSpace

theorem instComplete {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    CompleteSpace C.modelHilbert :=
  C.1.complete

def modelM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    letI := C.instNormed
    letI := C.instInner
    letI := C.instComplete
    VonNeumannAlgebra C.modelHilbert := by
  dsimp only [modelHilbert, instNormed, instInner, WStarHilbertCarrier.H,
    WStarHilbertCarrier.normedGroup, WStarHilbertCarrier.innerSpace]
  exact C.2.1

def modelA {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    letI := C.instNormed
    letI := C.instInner
    letI := C.instComplete
    VonNeumannAlgebra C.modelHilbert := by
  dsimp only [modelHilbert, instNormed, instInner, WStarHilbertCarrier.H,
    WStarHilbertCarrier.normedGroup, WStarHilbertCarrier.innerSpace]
  exact C.2.2.1

def iso {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    letI := C.instNormed
    letI := C.instInner
    letI := C.instComplete
    ↥P.M.toStarSubalgebra ≃⋆ₐ[ℂ] ↥C.modelM.toStarSubalgebra := by
  dsimp only [modelM, modelHilbert, instNormed, instInner, WStarHilbertCarrier.H,
    WStarHilbertCarrier.normedGroup, WStarHilbertCarrier.innerSpace]
  exact C.2.2.2.1

theorem modelLe {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P) :
    letI := C.instNormed
    letI := C.instInner
    letI := C.instComplete
    C.modelA ≤ C.modelM := by
  dsimp only [modelA, modelM, modelHilbert, instNormed, instInner, WStarHilbertCarrier.H,
    WStarHilbertCarrier.normedGroup, WStarHilbertCarrier.innerSpace]
  exact C.2.2.2.2.1

theorem diag_image {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H} (C : WStarCartanReconstructionContract P)
    (x : P.M.toStarSubalgebra) :
    letI := C.instNormed
    letI := C.instInner
    letI := C.instComplete
    (x : H →L[ℂ] H) ∈ P.A ↔ ((C.iso x : C.modelHilbert →L[ℂ] C.modelHilbert) ∈ C.modelA) := by
  dsimp only [iso, modelA, modelM, modelHilbert, instNormed, instInner, WStarHilbertCarrier.H,
    WStarHilbertCarrier.normedGroup, WStarHilbertCarrier.innerSpace]
  exact C.2.2.2.2.2 x

def mk {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P : WStarCartanPair H}
    (modelHilbert : Type*)
    (instNormed : NormedAddCommGroup modelHilbert)
    (instInner : letI := instNormed; InnerProductSpace ℂ modelHilbert)
    (instComplete : letI := instNormed; CompleteSpace modelHilbert)
    (modelM : letI := instNormed; letI := instInner; letI := instComplete;
      VonNeumannAlgebra modelHilbert)
    (modelA : letI := instNormed; letI := instInner; letI := instComplete;
      VonNeumannAlgebra modelHilbert)
    (modelLe : letI := instNormed; letI := instInner; letI := instComplete;
      modelA ≤ modelM)
    (iso : letI := instNormed; letI := instInner; letI := instComplete;
      P.M.toStarSubalgebra ≃⋆ₐ[ℂ] modelM.toStarSubalgebra)
    (diag_image : letI := instNormed; letI := instInner; letI := instComplete;
      ∀ x : P.M.toStarSubalgebra,
        (x : H →L[ℂ] H) ∈ P.A ↔ ((iso x : modelHilbert →L[ℂ] modelHilbert) ∈ modelA)) :
    WStarCartanReconstructionContract P := by
  refine ⟨⟨modelHilbert, instNormed, instInner, instComplete⟩, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [WStarHilbertCarrier.H, WStarHilbertCarrier.normedGroup,
      WStarHilbertCarrier.innerSpace]
    exact modelM
  · dsimp only [WStarHilbertCarrier.H, WStarHilbertCarrier.normedGroup,
      WStarHilbertCarrier.innerSpace]
    exact modelA
  · dsimp only [WStarHilbertCarrier.H, WStarHilbertCarrier.normedGroup,
      WStarHilbertCarrier.innerSpace]
    exact iso
  · dsimp only [WStarHilbertCarrier.H, WStarHilbertCarrier.normedGroup,
      WStarHilbertCarrier.innerSpace]
    exact modelLe
  · dsimp only [WStarHilbertCarrier.H, WStarHilbertCarrier.normedGroup,
      WStarHilbertCarrier.innerSpace]
    exact diag_image

end WStarCartanReconstructionContract

end TwistsAndReconstruction

/-! =========================================================================
    5. Concrete `Matrix (Fin 2) (Fin 2) ℂ` & `EuclideanSpace ℂ (Fin 2)`
       Cartan Pair Witnesses, Non-Uniqueness, Failure Witnesses & T16
    ========================================================================= -/

section ConcreteM2Witnesses

open scoped Matrix.Norms.L2Operator

@[reducible] def M2C : Type := Matrix (Fin 2) (Fin 2) ℂ
@[reducible] def H2C : Type := EuclideanSpace ℂ (Fin 2)

/-- Standard `2 × 2` matrix units `E_{ij}`. -/
def E00 : M2C := Matrix.of ![![1, 0], ![0, 0]]
def E01 : M2C := Matrix.of ![![0, 1], ![0, 0]]
def E10 : M2C := Matrix.of ![![0, 0], ![1, 0]]
def E11 : M2C := Matrix.of ![![0, 0], ![0, 1]]
def sigmaX : M2C := Matrix.of ![![0, 1], ![1, 0]]
def sigmaZ : M2C := Matrix.of ![![1, 0], ![0, -1]]
def iSigmaY : M2C := Matrix.of ![![0, 1], ![-1, 0]]

/-- OpenGauss T16 explicit matrix noncommutativity witness: `E₀₁ * E₁₀ ≠ E₁₀ * E₀₁` in `M₂(ℂ)`. -/
theorem m2_noncommutativity_witness : E01 * E10 ≠ E10 * E01 := by
  intro h
  have h00 := congrArg (fun M : M2C => M 0 0) h
  norm_num [E01, E10, Matrix.mul_apply, Fin.sum_univ_two] at h00

/-- Diagonal Cartan subalgebra `A_diag ⊆ M₂(ℂ)` (`X 0 1 = 0 ∧ X 1 0 = 0`). -/
def diagSubalgebra : StarSubalgebra ℂ M2C where
  carrier := {X : M2C | X 0 1 = 0 ∧ X 1 0 = 0}
  mul_mem' := by
    rintro X Y ⟨hX01, hX10⟩ ⟨hY01, hY10⟩
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hX01, hX10, hY01, hY10]
  one_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨hX01, hX10⟩ ⟨hY01, hY10⟩
    exact ⟨by simp [hX01, hY01], by simp [hX10, hY10]⟩
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' c := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  star_mem' := by
    rintro X ⟨hX01, hX10⟩
    simp [Matrix.star_apply, hX01, hX10]

/-- Flip/X-eigenbasis Cartan subalgebra `A_flip ⊆ M₂(ℂ)` (`X 0 0 = X 1 1 ∧ X 0 1 = X 1 0`). -/
def flipSubalgebra : StarSubalgebra ℂ M2C where
  carrier := {X : M2C | X 0 0 = X 1 1 ∧ X 0 1 = X 1 0}
  mul_mem' := by
    rintro X Y ⟨hXd, hXo⟩ ⟨hYd, hYo⟩
    refine ⟨?_, ?_⟩
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hXd, hXo, hYd, hYo]
      exact add_comm _ _
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, hXd, hXo, hYd, hYo]
      exact add_comm _ _
  one_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro X Y ⟨hXd, hXo⟩ ⟨hYd, hYo⟩
    exact ⟨by simp [hXd, hYd], by simp [hXo, hYo]⟩
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' c := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_apply]
  star_mem' := by
    rintro X ⟨hXd, hXo⟩
    simp [Matrix.star_apply, hXd, hXo]

private lemma diagSubalgebra_abelian : IsAbelianStarSubalgebra diagSubalgebra := by
  rintro A ⟨hA01, hA10⟩ B ⟨hB01, hB10⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hA01, hA10, hB01, hB10, mul_comm]

private lemma flipSubalgebra_abelian : IsAbelianStarSubalgebra flipSubalgebra := by
  rintro A ⟨hAd, hAo⟩ B ⟨hBd, hBo⟩
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hAd, hAo, hBd, hBo]
  · rw [mul_comm (A 1 1), mul_comm (A 1 0)]
  · rw [add_comm, mul_comm (A 1 1), mul_comm (A 1 0)]
  · rw [add_comm, mul_comm (A 1 0), mul_comm (A 1 1)]
  · rw [mul_comm (A 1 0), mul_comm (A 1 1)]

private lemma diagSubalgebra_masa : IsCStarMASA diagSubalgebra := by
  refine ⟨diagSubalgebra_abelian, fun X hX => ?_⟩
  have hz : sigmaZ ∈ diagSubalgebra := ⟨rfl, rfl⟩
  have hcomm := hX sigmaZ hz
  have h01 := congrArg (fun M : M2C => M 0 1) hcomm
  have h10 := congrArg (fun M : M2C => M 1 0) hcomm
  simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two] at h01 h10
  have hX01 : X 0 1 = 0 := by linear_combination h01 / 2
  have hX10 : X 1 0 = 0 := by linear_combination -h10 / 2
  exact ⟨hX01, hX10⟩

private lemma flipSubalgebra_masa : IsCStarMASA flipSubalgebra := by
  refine ⟨flipSubalgebra_abelian, fun X hX => ?_⟩
  have hx : sigmaX ∈ flipSubalgebra := ⟨rfl, rfl⟩
  have hcomm := hX sigmaX hx
  have h00 := congrArg (fun M : M2C => M 0 0) hcomm
  have h01 := congrArg (fun M : M2C => M 0 1) hcomm
  simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01
  exact ⟨h01.symm, h00.symm⟩

private lemma e00_normalizer_diag : IsNormalizer diagSubalgebra E00 := by
  refine ⟨fun a ⟨ha01, _⟩ => ⟨?_, ?_⟩, fun a ⟨ha01, _⟩ => ⟨?_, ?_⟩⟩ <;>
    norm_num [E00, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, ha01]

private lemma e01_normalizer_diag : IsNormalizer diagSubalgebra E01 := by
  refine ⟨fun a ⟨ha01, ha10⟩ => ⟨?_, ?_⟩, fun a ⟨ha01, ha10⟩ => ⟨?_, ?_⟩⟩ <;>
    norm_num [E01, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, ha01, ha10]

private lemma e10_normalizer_diag : IsNormalizer diagSubalgebra E10 := by
  refine ⟨fun a ⟨ha01, ha10⟩ => ⟨?_, ?_⟩, fun a ⟨ha01, ha10⟩ => ⟨?_, ?_⟩⟩ <;>
    norm_num [E10, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, ha01, ha10]

private lemma e11_normalizer_diag : IsNormalizer diagSubalgebra E11 := by
  refine ⟨fun a ⟨_, ha10⟩ => ⟨?_, ?_⟩, fun a ⟨_, ha10⟩ => ⟨?_, ?_⟩⟩ <;>
    norm_num [E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, ha10]

private lemma diagSubalgebra_regular :
    Dense (Submodule.span ℂ {n : M2C | IsNormalizer diagSubalgebra n} : Set M2C) := by
  have htop : Submodule.span ℂ {n : M2C | IsNormalizer diagSubalgebra n} = ⊤ := by
    rw [eq_top_iff]
    intro X _
    have hdecomp : X = X 0 0 • E00 + X 0 1 • E01 + X 1 0 • E10 + X 1 1 • E11 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span e00_normalizer_diag)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span e01_normalizer_diag)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span e10_normalizer_diag)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span e11_normalizer_diag)
  rw [htop]
  exact dense_univ

private lemma one_normalizer_flip : IsNormalizer flipSubalgebra (1 : M2C) :=
  isNormalizer_one flipSubalgebra

private lemma sigmaX_normalizer_flip : IsNormalizer flipSubalgebra sigmaX :=
  isNormalizer_of_mem ⟨rfl, rfl⟩

private lemma sigmaZ_normalizer_flip : IsNormalizer flipSubalgebra sigmaZ := by
  refine ⟨fun a ⟨had, hao⟩ => ⟨?_, ?_⟩, fun a ⟨had, hao⟩ => ⟨?_, ?_⟩⟩ <;>
    norm_num [sigmaZ, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, had, hao]

private lemma iSigmaY_normalizer_flip : IsNormalizer flipSubalgebra iSigmaY := by
  refine ⟨fun a ⟨had, hao⟩ => ⟨?_, ?_⟩, fun a ⟨had, hao⟩ => ⟨?_, ?_⟩⟩ <;>
    norm_num [iSigmaY, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct, had, hao]

private lemma flipSubalgebra_regular :
    Dense (Submodule.span ℂ {n : M2C | IsNormalizer flipSubalgebra n} : Set M2C) := by
  have htop : Submodule.span ℂ {n : M2C | IsNormalizer flipSubalgebra n} = ⊤ := by
    rw [eq_top_iff]
    intro X _
    let c0 : ℂ := (X 0 0 + X 1 1) / 2
    let c1 : ℂ := (X 0 1 + X 1 0) / 2
    let c2 : ℂ := (X 0 0 - X 1 1) / 2
    let c3 : ℂ := (X 0 1 - X 1 0) / 2
    have hdecomp : X = c0 • (1 : M2C) + c1 • sigmaX + c2 • sigmaZ + c3 • iSigmaY := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [c0, c1, c2, c3, sigmaX, sigmaZ, iSigmaY] <;> ring
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.smul_mem _ _ (Submodule.subset_span one_normalizer_flip)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span sigmaX_normalizer_flip)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span sigmaZ_normalizer_flip)
    · exact Submodule.smul_mem _ _ (Submodule.subset_span iSigmaY_normalizer_flip)
  rw [htop]
  exact dense_univ

/-- Diagonal conditional expectation `E_diag(X) = diag(X₀₀, X₁₁)` on `M₂(ℂ)`. -/
def diagCondExpM2 : FaithfulConditionalExpectation M2C diagSubalgebra :=
  FaithfulConditionalExpectation.mk
    { toFun := fun X => ⟨Matrix.of ![![X 0 0, 0], ![0, X 1 1]], ⟨rfl, rfl⟩⟩
      map_add' := fun X Y => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun c X => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp }
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp)
    (fun X => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply])
    (fun a => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [a.2.1, a.2.2])
    (fun a X => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a.2.1, a.2.2])
    (fun X a => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, a.2.1, a.2.2])
    (fun X hX => by
      have h00 := congrArg (fun A : diagSubalgebra => (A : M2C) 0 0) hX
      have h11 := congrArg (fun A : diagSubalgebra => (A : M2C) 1 1) hX
      simp [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at h00 h11
      have hc0 : ‖X 0 0‖ ^ 2 + ‖X 1 0‖ ^ 2 = 0 := by
        have hr := congrArg Complex.re h00
        simpa [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using hr
      have hc1 : ‖X 0 1‖ ^ 2 + ‖X 1 1‖ ^ 2 = 0 := by
        have hr := congrArg Complex.re h11
        simpa [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using hr
      have hX00 : X 0 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖]))
      have hX10 : X 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖]))
      have hX01 : X 0 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
      have hX11 : X 1 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hX00, hX01, hX10, hX11])

/-- Flip conditional expectation `E_flip(X) = ((X₀₀+X₁₁)/2)·1 + ((X₀₁+X₁₀)/2)·σₓ` on `M₂(ℂ)`. -/
def flipCondExpM2 : FaithfulConditionalExpectation M2C flipSubalgebra :=
  FaithfulConditionalExpectation.mk
    { toFun := fun X =>
        ⟨((X 0 0 + X 1 1) / 2) • (1 : M2C) + ((X 0 1 + X 1 0) / 2) • sigmaX,
          by
            refine ⟨?_, ?_⟩ <;> simp [sigmaX]⟩
      map_add' := fun X Y => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sigmaX] <;> ring
      map_smul' := fun c X => by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [sigmaX] <;> ring }
    (by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sigmaX])
    (fun X => by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [sigmaX, Matrix.star_apply, add_comm])
    (fun a => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sigmaX, a.2.1, a.2.2])
    (fun a X => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two, a.2.1, a.2.2] <;> ring)
    (fun X a => by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [sigmaX, Matrix.mul_apply, Fin.sum_univ_two, a.2.1, a.2.2] <;> ring)
    (fun X hX => by
      have h00 := congrArg (fun A : flipSubalgebra => (A : M2C) 0 0) hX
      simp [sigmaX, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] at h00
      have htrace : (starRingEnd ℂ (X 0 0) * X 0 0 + starRingEnd ℂ (X 1 0) * X 1 0) +
          (starRingEnd ℂ (X 0 1) * X 0 1 + starRingEnd ℂ (X 1 1) * X 1 1) = 0 := by
        have h2 := congrArg (· * 2) h00
        simp only [zero_mul] at h2
        linear_combination h2 / 2
      have hr := congrArg Complex.re htrace
      simp only [Complex.add_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
        Complex.zero_re] at hr
      have hX00 : X 0 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
      have hX10 : X 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
      have hX01 : X 0 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
      have hX11 : X 1 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
        linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hX00, hX01, hX10, hX11])

/-- First concrete C*-Cartan pair `(M₂(ℂ), A_diag)`. -/
def diagCStarCartanPairM2 : CStarCartanPair M2C :=
  CStarCartanPair.mk
    diagSubalgebra
    (let _ : FiniteDimensional ℂ M2C := inferInstance
     diagSubalgebra.toSubmodule.closed_of_finiteDimensional)
    diagSubalgebra_abelian
    diagSubalgebra_masa
    diagSubalgebra_regular
    diagCondExpM2

/-- Second concrete C*-Cartan pair `(M₂(ℂ), A_flip)` on the same ambient algebra `M₂(ℂ)`. -/
def flipCStarCartanPairM2 : CStarCartanPair M2C :=
  CStarCartanPair.mk
    flipSubalgebra
    (let _ : FiniteDimensional ℂ M2C := inferInstance
     flipSubalgebra.toSubmodule.closed_of_finiteDimensional)
    flipSubalgebra_abelian
    flipSubalgebra_masa
    flipSubalgebra_regular
    flipCondExpM2

def diagNonUnitalCartanPairM2 : NonUnitalCStarCartanPair M2C :=
  nonUnitalCartanPairOfUnital diagCStarCartanPairM2

/-- Pair-dependence witness: two genuinely distinct Cartan subalgebras on the same `M₂(ℂ)`. -/
theorem cartanPair_depends_on_subalgebra_witness :
    diagCStarCartanPairM2.A ≠ flipCStarCartanPairM2.A := by
  intro h
  have hmem : E00 ∈ flipCStarCartanPairM2.A := by
    rw [← h]
    exact (⟨rfl, rfl⟩ : E00 ∈ diagCStarCartanPairM2.A)
  have h00 := hmem.1
  norm_num [E00] at h00

/-- Scalar subalgebra `⊥ = ℂ • 1 ⊆ M₂(ℂ)` has a faithful conditional expectation
and is abelian, yet fails the MASA axiom (`¬ IsCStarMASA ⊥`). -/
theorem scalarSubalgebra_not_masa_m2 :
    IsAbelianStarSubalgebra (⊥ : StarSubalgebra ℂ M2C) ∧
      Nonempty (FaithfulConditionalExpectation M2C (⊥ : StarSubalgebra ℂ M2C)) ∧
      ¬ IsCStarMASA (⊥ : StarSubalgebra ℂ M2C) := by
  refine ⟨?_, ⟨?_⟩, ?_⟩
  · rintro _ ⟨c, rfl⟩ _ ⟨d, rfl⟩
    change algebraMap ℂ M2C c * algebraMap ℂ M2C d = algebraMap ℂ M2C d * algebraMap ℂ M2C c
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul]
    rw [mul_comm]
  · refine
      FaithfulConditionalExpectation.mk
        { toFun := fun X => ⟨algebraMap ℂ M2C ((X 0 0 + X 1 1) / 2),
            StarSubalgebra.algebraMap_mem _ _⟩
          map_add' := fun X Y => by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Algebra.algebraMap_eq_smul_one] <;> ring
          map_smul' := fun c X => by
            ext i j
            fin_cases i <;> fin_cases j <;>
              simp [Algebra.algebraMap_eq_smul_one] <;> ring }
        (by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Algebra.algebraMap_eq_smul_one])
        (fun X => by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Algebra.algebraMap_eq_smul_one, Matrix.star_apply])
        (fun a => by
          rcases a with ⟨_, c, rfl⟩
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Algebra.algebraMap_eq_smul_one])
        (fun ⟨_, c, rfl⟩ X => by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Algebra.algebraMap_eq_smul_one] <;> ring)
        (fun X ⟨_, c, rfl⟩ => by
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [Algebra.algebraMap_eq_smul_one])
        (fun X hX => by
          have h00 := congrArg (fun A : (⊥ : StarSubalgebra ℂ M2C) => (A : M2C) 0 0) hX
          simp [Algebra.algebraMap_eq_smul_one, Matrix.mul_apply,
            Matrix.star_apply, Fin.sum_univ_two] at h00
          have hr := congrArg Complex.re (congrArg (· * 2) h00)
          simp only [Complex.mul_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            Complex.add_re, Complex.re_ofNat, Complex.im_ofNat, Complex.zero_re, mul_zero,
            sub_zero] at hr
          have hX00 : X 0 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
            linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
          have hX10 : X 1 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
            linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
          have hX01 : X 0 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
            linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
          have hX11 : X 1 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by
            linarith [sq_nonneg ‖X 0 0‖, sq_nonneg ‖X 1 0‖, sq_nonneg ‖X 0 1‖, sq_nonneg ‖X 1 1‖]))
          ext i j
          fin_cases i <;> fin_cases j <;> simp [hX00, hX01, hX10, hX11])
  · rintro ⟨_, hMax⟩
    have hmem : sigmaZ ∈ (⊥ : StarSubalgebra ℂ M2C) := by
      refine hMax sigmaZ ?_
      rintro _ ⟨c, rfl⟩
      simp [Algebra.algebraMap_eq_smul_one]
    rcases hmem with ⟨c, hc⟩
    have h00 := congrArg (fun M : M2C => M 0 0) hc
    have h11 := congrArg (fun M : M2C => M 1 1) hc
    norm_num [sigmaZ, Algebra.algebraMap_eq_smul_one, Matrix.one_apply] at h00 h11
    have hc1 : c = 1 := h00
    have hc2 : c = -1 := h11
    rw [hc1] at hc2
    norm_num at hc2

/-- Singular MASA failure witness: if a closed proper `*`-subalgebra `A ⊊ B` has no
normalizers outside `A` (`N_B(A) ⊆ A`), then `span N_B(A)` is not dense in `B`. -/
theorem singular_masa_not_regular {B : Type*} [CStarAlgebra B] (A : StarSubalgebra ℂ B)
    (hClosed : IsClosed (A : Set B)) (hProper : ∃ x : B, x ∉ A)
    (hSing : ∀ n : B, IsNormalizer A n → n ∈ A) :
    ¬ Dense (Submodule.span ℂ {n : B | IsNormalizer A n} : Set B) := by
  intro hDense
  have hsub : (Submodule.span ℂ {n : B | IsNormalizer A n} : Set B) ⊆ (A : Set B) := by
    intro y hy
    change y ∈ A.toSubmodule
    have hle : Submodule.span ℂ {n : B | IsNormalizer A n} ≤ A.toSubmodule :=
      Submodule.span_le.mpr fun n hn => hSing n hn
    exact hle hy
  have hcl : closure (Submodule.span ℂ {n : B | IsNormalizer A n} : Set B) ⊆ (A : Set B) :=
    closure_minimal hsub hClosed
  rw [hDense.closure_eq] at hcl
  rcases hProper with ⟨x, hx⟩
  exact hx (hcl (Set.mem_univ x))

/-- Lift a closed `*`-subalgebra `A ⊆ M₂(ℂ)` with `A' ∩ M₂(ℂ) = A` to a
`VonNeumannAlgebra H2C` via `Matrix.toEuclideanCLM`. -/
def vnaOfM2StarSubalgebra (A : StarSubalgebra ℂ M2C)
    (hCent : ∀ X : M2C, (∀ a ∈ A, a * X = X * a) → X ∈ A)
    (hAb : IsAbelianStarSubalgebra A) : VonNeumannAlgebra H2C where
  toStarSubalgebra := A.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toStarAlgHom
  centralizer_centralizer' := by
    have hA_eq : (A.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toStarAlgHom :
        Set (H2C →L[ℂ] H2C)) =
        Set.centralizer (A.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toStarAlgHom :
          Set (H2C →L[ℂ] H2C)) := by
      ext T
      constructor
      · rintro ⟨a, ha, rfl⟩ S ⟨b, hb, rfl⟩
        change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) b *
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) a =
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) a *
            (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) b
        rw [← map_mul, ← map_mul, hAb b hb a ha]
      · intro hT
        let X : M2C := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm T
        have hX : X ∈ A := by
          refine hCent X fun a ha => ?_
          have hcomm := hT (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a) ⟨a, ha, rfl⟩
          have hback := congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm hcomm
          simpa [X] using hback
        exact ⟨X, hX, (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply T⟩
    change (A.map (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toStarAlgHom :
        Set (H2C →L[ℂ] H2C)).centralizer.centralizer = _
    rw [← hA_eq]
    exact hA_eq.symm

def diagVNAH2 : VonNeumannAlgebra H2C :=
  vnaOfM2StarSubalgebra diagSubalgebra diagSubalgebra_masa.2 diagSubalgebra_abelian

def flipVNAH2 : VonNeumannAlgebra H2C :=
  vnaOfM2StarSubalgebra flipSubalgebra flipSubalgebra_masa.2 flipSubalgebra_abelian

private lemma vnaH2Top_centralizer_eq :
    Set.centralizer (Set.centralizer (Set.univ : Set (H2C →L[ℂ] H2C))) = Set.univ := by
  ext T
  simp only [Set.mem_univ, iff_true]
  intro S hS
  -- Wait: any `S ∈ Set.centralizer Set.univ` commutes with `T`!
  exact (hS T (Set.mem_univ T)).symm

def fullVNAH2 : VonNeumannAlgebra H2C where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := vnaH2Top_centralizer_eq

private lemma toEuclideanCLM_map_star (X : M2C) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (star X) =
      star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X) :=
  @map_star (M2C ≃⋆ₐ[ℂ] (H2C →L[ℂ] H2C)) M2C (H2C →L[ℂ] H2C) _ _ _ _
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) X

private lemma toEuclideanCLM_map_mul (X Y : M2C) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (X * Y) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X *
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) Y :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).toRingEquiv.map_mul X Y

private lemma toEuclideanCLM_symm_map_star (T : H2C →L[ℂ] H2C) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (star T) =
      star ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm T) := by
  rw [StarAlgEquiv.symm_apply_eq, toEuclideanCLM_map_star, StarAlgEquiv.apply_symm_apply]

private lemma toEuclideanCLM_symm_map_mul (S T : H2C →L[ℂ] H2C) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (S * T) =
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm S *
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm T := by
  rw [StarAlgEquiv.symm_apply_eq, toEuclideanCLM_map_mul,
    StarAlgEquiv.apply_symm_apply, StarAlgEquiv.apply_symm_apply]

private lemma tendsto_lin4 {f00 f01 f10 f11 : ℕ → ℂ} {a00 a01 a10 a11 c00 c01 c10 c11 : ℂ}
    (h00 : Filter.Tendsto f00 Filter.atTop (nhds a00))
    (h01 : Filter.Tendsto f01 Filter.atTop (nhds a01))
    (h10 : Filter.Tendsto f10 Filter.atTop (nhds a10))
    (h11 : Filter.Tendsto f11 Filter.atTop (nhds a11)) :
    Filter.Tendsto (fun i => f00 i * c00 + f01 i * c01 + f10 i * c10 + f11 i * c11)
      Filter.atTop (nhds (a00 * c00 + a01 * c01 + a10 * c10 + a11 * c11)) :=
  (((h00.mul_const _).add (h01.mul_const _)).add (h10.mul_const _)).add (h11.mul_const _)

private lemma tendsto_m2c_linear (Φ : M2C → ℂ)
    (hΦ_add : ∀ M N : M2C, Φ (M + N) = Φ M + Φ N)
    (hΦ_smul : ∀ (c : ℂ) (M : M2C), Φ (c • M) = c * Φ M)
    (F : ℕ → M2C) (U : M2C)
    (hEntry : ∀ k l : Fin 2, Filter.Tendsto (fun i => F i k l) Filter.atTop (nhds (U k l))) :
    Filter.Tendsto (fun i => Φ (F i)) Filter.atTop (nhds (Φ U)) := by
  have hΦ_eq : ∀ M : M2C,
      Φ M = M 0 0 * Φ E00 + M 0 1 * Φ E01 + M 1 0 * Φ E10 + M 1 1 * Φ E11 := fun M => by
    have hM : M = M 0 0 • E00 + M 0 1 • E01 + M 1 0 • E10 + M 1 1 • E11 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
    conv_lhs => rw [hM]
    rw [hΦ_add, hΦ_add, hΦ_add, hΦ_smul, hΦ_smul, hΦ_smul, hΦ_smul]
  have hseq : (fun i => Φ (F i)) =
      fun i => F i 0 0 * Φ E00 + F i 0 1 * Φ E01 + F i 1 0 * Φ E10 + F i 1 1 * Φ E11 :=
    funext fun i => hΦ_eq (F i)
  rw [hseq, hΦ_eq U]
  exact tendsto_lin4 (hEntry 0 0) (hEntry 0 1) (hEntry 1 0) (hEntry 1 1)

private lemma condExpWStarOfM2_wot (A : StarSubalgebra ℂ M2C)
    (E : FaithfulConditionalExpectation M2C A)
    (x : ℕ → fullVNAH2.toStarSubalgebra) (u : fullVNAH2.toStarSubalgebra)
    (hWOT : ∀ ξ η : H2C, Filter.Tendsto (fun i => inner ℂ ξ ((x i : H2C →L[ℂ] H2C) η))
      Filter.atTop (nhds (inner ℂ ξ ((u : H2C →L[ℂ] H2C) η))))
    (ξ η : H2C) :
    Filter.Tendsto
      (fun i => inner ℂ ξ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (x i).1) : M2C) η))
      Filter.atTop
      (nhds (inner ℂ ξ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm u.1) : M2C) η))) := by
  let e : Fin 2 → H2C := EuclideanSpace.basisFun (Fin 2) ℂ
  have hEntry : ∀ k l : Fin 2,
      Filter.Tendsto
        (fun i => ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (x i).1) k l)
        Filter.atTop
        (nhds (((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm u.1) k l)) := by
    intro k l
    have hek : (e k).ofLp = Pi.single k (1 : ℂ) := by
      ext m; by_cases hm : m = k <;> simp [e, hm]
    have hel : (e l).ofLp = Pi.single l (1 : ℂ) := by
      ext m; by_cases hm : m = l <;> simp [e, hm]
    have hid : ∀ T : H2C →L[ℂ] H2C,
        inner ℂ (e k) (T (e l)) =
          ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm T) k l := by
      intro T
      have hT := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply T
      conv_lhs => rw [← hT]
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, hek, hel]
      fin_cases k <;> fin_cases l <;> simp [Matrix.mulVec, dotProduct]
    simpa [hid] using hWOT (e k) (e l)
  exact tendsto_m2c_linear
    (fun M => inner ℂ ξ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E.toLinearMap M : M2C) η))
    (fun M N => by simp only [map_add, AddMemClass.coe_add, add_apply, inner_add_right])
    (fun c M => by simp only [map_smul, SetLike.val_smul, smul_apply, inner_smul_right])
    (fun i => (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (x i).1)
    ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm u.1)
    hEntry

private def condExpWStarOfM2 (A : StarSubalgebra ℂ M2C) (hCent : ∀ X : M2C, (∀ a ∈ A, a * X = X * a) → X ∈ A)
    (hAb : IsAbelianStarSubalgebra A) (E : FaithfulConditionalExpectation M2C A)
    (hPos : ∀ X : M2C, (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X).IsPositive →
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (E.toLinearMap X : M2C)).IsPositive) :
    WStarNormalConditionalExpectation fullVNAH2 (vnaOfM2StarSubalgebra A hCent hAb)
      (fun _ _ => trivial) :=
  WStarNormalConditionalExpectation.mk
    { toFun := fun x =>
        ⟨Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C),
          ⟨_, (E.toLinearMap _).2, rfl⟩⟩
      map_add' := fun x y => by
        ext1
        simp [map_add]
      map_smul' := fun c x => by
        ext1
        simp [map_smul] }
    (by
      ext1
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm 1) : M2C) = 1
      simp [E.map_one])
    (fun x => by
      ext1
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm (star x.1)) : M2C) =
        star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C))
      rw [toEuclideanCLM_symm_map_star, E.map_star]
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (star (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C)) = _
      rw [toEuclideanCLM_map_star])
    (fun a => by
      rcases a with ⟨T, ⟨a, ha, rfl⟩⟩
      ext1
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a)) : M2C) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a
      simp [E.map_subalgebra ⟨a, ha⟩])
    (fun a x => by
      rcases a with ⟨T, ⟨a, ha, rfl⟩⟩
      ext1
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a * x.1)) : M2C) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a *
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C)
      rw [toEuclideanCLM_symm_map_mul,
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm_apply_apply,
        E.bimodule_left ⟨a, ha⟩]
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (a * (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C)) = _
      rw [toEuclideanCLM_map_mul])
    (fun x a => by
      rcases a with ⟨T, ⟨a, ha, rfl⟩⟩
      ext1
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm
          (x.1 * Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a)) : M2C) =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C) *
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a
      rw [toEuclideanCLM_symm_map_mul,
        (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm_apply_apply,
        E.bimodule_right _ ⟨a, ha⟩]
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C) * a) = _
      rw [toEuclideanCLM_map_mul])
    (fun x hx => by
      have h0 : E.toLinearMap (star ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) *
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) = 0 := by
        ext1
        have h1 := congrArg Subtype.val hx
        have h2 := congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm h1
        simpa [toEuclideanCLM_symm_map_mul, toEuclideanCLM_symm_map_star] using h2
      have hmx := E.faithful _ h0
      ext1
      have h3 := congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) hmx
      simpa using h3)
    (fun x hx => by
      change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (E.toLinearMap ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x.1) : M2C)).IsPositive
      apply hPos
      simpa using hx)
    (fun x u hWOT ξ η => condExpWStarOfM2_wot A E x u hWOT ξ η)

private lemma diagCondExpM2_pos (X : M2C)
    (hX : (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X).IsPositive) :
    (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagCondExpM2.toLinearMap X : M2C)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def' (𝕜 := ℂ)]
  have hXstar : star X = X := by
    apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (star X) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) X
    rw [toEuclideanCLM_map_star, hX.isSelfAdjoint.star_eq]
  have hcd_star : star (diagCondExpM2.toLinearMap X : M2C) = (diagCondExpM2.toLinearMap X : M2C) := by
    have h := congrArg Subtype.val (diagCondExpM2.map_star X)
    simpa [hXstar] using h.symm
  have hsymm : IsSelfAdjoint (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (diagCondExpM2.toLinearMap X : M2C)) := by
    change star (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagCondExpM2.toLinearMap X : M2C)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (diagCondExpM2.toLinearMap X : M2C)
    rw [← toEuclideanCLM_map_star, hcd_star]
  refine ⟨hsymm, fun η => ?_⟩
  let e0 : H2C := EuclideanSpace.basisFun (Fin 2) ℂ 0
  let e1 : H2C := EuclideanSpace.basisFun (Fin 2) ℂ 1
  have he0_of : e0.ofLp = ![1, 0] := by ext i; fin_cases i <;> simp [e0]
  have he1_of : e1.ofLp = ![0, 1] := by ext i; fin_cases i <;> simp [e1]
  have h00 : 0 ≤ Complex.re (X 0 0) := by
    have h := hX.re_inner_nonneg_right e0
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, he0_of] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have h11 : 0 ≤ Complex.re (X 1 1) := by
    have h := hX.re_inner_nonneg_right e1
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, he1_of] at h
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  have him0 : Complex.im (X 0 0) = 0 := by
    have := congrArg (fun M : M2C => M 0 0) hXstar
    simpa [Matrix.star_apply] using Complex.conj_eq_iff_im.mp this
  have him1 : Complex.im (X 1 1) = 0 := by
    have := congrArg (fun M : M2C => M 1 1) hXstar
    simpa [Matrix.star_apply] using Complex.conj_eq_iff_im.mp this
  have hX00r : X 0 0 = (Complex.re (X 0 0) : ℂ) := Complex.ext rfl him0
  have hX11r : X 1 1 = (Complex.re (X 1 1) : ℂ) := Complex.ext rfl him1
  change 0 ≤ Complex.re (inner ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (diagCondExpM2.toLinearMap X : M2C) η) η)
  have hinner :
      inner ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          (diagCondExpM2.toLinearMap X : M2C) η) η =
        (X 0 0 : ℂ) * (star (η.ofLp 0) * η.ofLp 0) +
          (X 1 1 : ℂ) * (star (η.ofLp 1) * η.ofLp 1) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM]
    simp only [Pi.star_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.isValue,
      diagCondExpM2, FaithfulConditionalExpectation.toLinearMap,
      FaithfulConditionalExpectation.mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      add_zero, zero_mul, zero_add]
    have hs0 : star (X 0 0) = X 0 0 := by rw [hX00r]; exact Complex.conj_ofReal _
    have hs1 : star (X 1 1) = X 1 1 := by rw [hX11r]; exact Complex.conj_ofReal _
    have ht : ∀ a b c : ℂ, a * (b * c) = c * (b * a) := fun a b c => by
      rw [mul_comm b a, ← mul_assoc, mul_comm _ c]
    rw [star_mul, star_mul, hs0, hs1,
      ht (η.ofLp 0) (star (η.ofLp 0)) (X 0 0),
      ht (η.ofLp 1) (star (η.ofLp 1)) (X 1 1)]
  have hexp : Complex.re (inner ℂ (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (diagCondExpM2.toLinearMap X : M2C) η) η) =
      Complex.re (X 0 0) * ‖η 0‖ ^ 2 + Complex.re (X 1 1) * ‖η 1‖ ^ 2 := by
    rw [hinner, hX00r, hX11r, Complex.add_re]
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hexp]
  exact add_nonneg (mul_nonneg h00 (sq_nonneg _)) (mul_nonneg h11 (sq_nonneg _))

def diagWStarCondExpM2 :
    WStarNormalConditionalExpectation fullVNAH2 diagVNAH2 (fun _ _ => trivial) :=
  condExpWStarOfM2 diagSubalgebra diagSubalgebra_masa.2 diagSubalgebra_abelian
    diagCondExpM2 diagCondExpM2_pos

private lemma diagVNAH2_pin_regular :
    Set.centralizer (Set.centralizer
      {v : H2C →L[ℂ] H2C | v ∈ fullVNAH2 ∧ IsPartialIsometryNormalizer diagVNAH2.toStarSubalgebra v}) =
      (fullVNAH2 : Set (H2C →L[ℂ] H2C)) := by
  ext T
  rw [SetLike.mem_coe]
  change T ∈ Set.centralizer (Set.centralizer
    {v : H2C →L[ℂ] H2C | v ∈ fullVNAH2 ∧ IsPartialIsometryNormalizer diagVNAH2.toStarSubalgebra v}) ↔ True
  simp only [iff_true]
  intro S hS
  have he00 : IsPartialIsometryNormalizer diagVNAH2.toStarSubalgebra
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E00) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_star, ← map_mul, ← map_mul]
      refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E00, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · exact ⟨E00, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E00, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · exact ⟨E00, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E00, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨E00 * a * star E00, e00_normalizer_diag.1 a ha, by simp [map_mul, map_star]⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨star E00 * a * E00, e00_normalizer_diag.2 a ha, by simp [map_mul, map_star]⟩
  have he01 : IsPartialIsometryNormalizer diagVNAH2.toStarSubalgebra
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E01) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_star, ← map_mul, ← map_mul]
      refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E01, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · exact ⟨E11, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E01, E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · exact ⟨E00, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E01, E00, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨E01 * a * star E01, e01_normalizer_diag.1 a ha, by simp [map_mul, map_star]⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨star E01 * a * E01, e01_normalizer_diag.2 a ha, by simp [map_mul, map_star]⟩
  have he10 : IsPartialIsometryNormalizer diagVNAH2.toStarSubalgebra
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E10) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_star, ← map_mul, ← map_mul]
      refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E10, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · exact ⟨E00, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E10, E00, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · exact ⟨E11, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E10, E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨E10 * a * star E10, e10_normalizer_diag.1 a ha, by simp [map_mul, map_star]⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨star E10 * a * E10, e10_normalizer_diag.2 a ha, by simp [map_mul, map_star]⟩
  have he11 : IsPartialIsometryNormalizer diagVNAH2.toStarSubalgebra
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E11) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← map_star, ← map_mul, ← map_mul]
      refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]
    · exact ⟨E11, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · exact ⟨E11, ⟨rfl, rfl⟩, by
        rw [← map_star, ← map_mul]
        refine congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)) ?_
        ext i j; fin_cases i <;> fin_cases j <;>
          norm_num [E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, Matrix.vecMul, dotProduct]⟩
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨E11 * a * star E11, e11_normalizer_diag.1 a ha, by simp [map_mul, map_star]⟩
      · rintro _ ⟨a, ha, rfl⟩
        exact ⟨star E11 * a * E11, e11_normalizer_diag.2 a ha, by simp [map_mul, map_star]⟩
  let X : M2C := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm T
  have hT_eq : T = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (X 0 0 • E00 + X 0 1 • E01 + X 1 0 • E10 + X 1 1 • E11) := by
    have hdecomp : X = X 0 0 • E00 + X 0 1 • E01 + X 1 0 • E10 + X 1 1 • E11 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, E11]
    rw [← hdecomp]
    exact ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply T).symm
  have hS00 := hS (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E00) ⟨trivial, he00⟩
  have hS01 := hS (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E01) ⟨trivial, he01⟩
  have hS10 := hS (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E10) ⟨trivial, he10⟩
  have hS11 := hS (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) E11) ⟨trivial, he11⟩
  rw [hT_eq]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [hS00, hS01, hS10, hS11]

def diagWStarCartanPairM2 : WStarCartanPair H2C :=
  WStarCartanPair.mk
    fullVNAH2
    diagVNAH2
    (fun _ _ => trivial)
    (by
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a *
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) b =
        Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) b *
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a
      rw [← map_mul, ← map_mul, diagSubalgebra_abelian a ha b hb])
    (by
      refine ⟨fun _ _ => trivial, ?_, fun x _ hxC => ?_⟩
      · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        change Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a *
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) b =
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) b *
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a
        rw [← map_mul, ← map_mul, diagSubalgebra_abelian a ha b hb]
      · rw [VonNeumannAlgebra.mem_commutant_iff] at hxC
        let X : M2C := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm x
        have hX : X ∈ diagSubalgebra := by
          refine diagSubalgebra_masa.2 X fun a ha => ?_
          have hc := hxC (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) a) ⟨a, ha, rfl⟩
          have hb := congrArg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm hc
          simpa [X] using hb
        exact ⟨X, hX, (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply x⟩)
    diagVNAH2_pin_regular
    diagWStarCondExpM2

/-- First Gelfand character `χ₀(X) = X 0 0` on `diagSubalgebra`. -/
def diagChar0 : WeakDual.characterSpace ℂ diagSubalgebra :=
  letI : IsClosed (diagSubalgebra : Set M2C) := diagCStarCartanPairM2.closed
  letI : CompleteSpace diagSubalgebra := diagCStarCartanPairM2.closed.completeSpace_coe
  WeakDual.CharacterSpace.equivAlgHom.symm
    { toFun := fun a => (a : M2C) 0 0
      map_one' := rfl
      map_mul' := fun a b => by
        simp [Matrix.mul_apply, Fin.sum_univ_two, a.2.1, b.2.2]
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }

/-- Second Gelfand character `χ₁(X) = X 1 1` on `diagSubalgebra`. -/
def diagChar1 : WeakDual.characterSpace ℂ diagSubalgebra :=
  letI : IsClosed (diagSubalgebra : Set M2C) := diagCStarCartanPairM2.closed
  letI : CompleteSpace diagSubalgebra := diagCStarCartanPairM2.closed.completeSpace_coe
  WeakDual.CharacterSpace.equivAlgHom.symm
    { toFun := fun a => (a : M2C) 1 1
      map_one' := rfl
      map_mul' := fun a b => by
        simp [Matrix.mul_apply, Fin.sum_univ_two, a.2.2, b.2.1]
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun c => by simp [Algebra.algebraMap_eq_smul_one] }

lemma diagChar0_apply (a : diagSubalgebra) : diagChar0 a = (a : M2C) 0 0 := rfl

lemma diagChar1_apply (a : diagSubalgebra) : diagChar1 a = (a : M2C) 1 1 := rfl

theorem diagChar0_ne_diagChar1 : diagChar0 ≠ diagChar1 := by
  intro h
  have h00 := congrArg (fun χ : WeakDual.characterSpace ℂ diagSubalgebra =>
    χ ⟨E00, rfl, rfl⟩) h
  norm_num [diagChar0_apply, diagChar1_apply, E00] at h00

theorem diagChar_cases (χ : WeakDual.characterSpace ℂ diagSubalgebra) :
    χ = diagChar0 ∨ χ = diagChar1 := by
  have he00_idem : (⟨E00, rfl, rfl⟩ : diagSubalgebra) * ⟨E00, rfl, rfl⟩ = ⟨E00, rfl, rfl⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
  have he11_idem : (⟨E11, rfl, rfl⟩ : diagSubalgebra) * ⟨E11, rfl, rfl⟩ = ⟨E11, rfl, rfl⟩ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11]
  have he00_add_e11 : (⟨E00, rfl, rfl⟩ : diagSubalgebra) + ⟨E11, rfl, rfl⟩ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11]
  have he00_mul_e11 : (⟨E00, rfl, rfl⟩ : diagSubalgebra) * ⟨E11, rfl, rfl⟩ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11]
  have hsq0 : χ ⟨E00, rfl, rfl⟩ * χ ⟨E00, rfl, rfl⟩ = χ ⟨E00, rfl, rfl⟩ := by
    rw [← map_mul, he00_idem]
  have hsum : χ ⟨E00, rfl, rfl⟩ + χ ⟨E11, rfl, rfl⟩ = 1 := by
    rw [← map_add, he00_add_e11, map_one]
  have h0_or_1 : χ ⟨E00, rfl, rfl⟩ = 0 ∨ χ ⟨E00, rfl, rfl⟩ = 1 := by
    have hfac : χ ⟨E00, rfl, rfl⟩ * (χ ⟨E00, rfl, rfl⟩ - 1) = 0 := by linear_combination hsq0
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hdecomp : ∀ a : diagSubalgebra,
      a = (a : M2C) 0 0 • ⟨E00, rfl, rfl⟩ + (a : M2C) 1 1 • ⟨E11, rfl, rfl⟩ := by
    intro a
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E00, E11, a.2.1, a.2.2]
  rcases h0_or_1 with h0 | h1
  · right
    have hE11 : χ ⟨E11, rfl, rfl⟩ = 1 := by linear_combination hsum - h0
    ext a
    conv_lhs => rw [hdecomp a]
    simp only [map_add, map_smul, smul_eq_mul, h0, hE11, mul_zero, mul_one, zero_add]
    rfl
  · left
    have hE11 : χ ⟨E11, rfl, rfl⟩ = 0 := by linear_combination hsum - h1
    ext a
    conv_lhs => rw [hdecomp a]
    simp only [map_add, map_smul, smul_eq_mul, h1, hE11, mul_one, mul_zero, add_zero]
    rfl

lemma diagCharSpace_discreteTopology :
    DiscreteTopology (WeakDual.characterSpace ℂ diagSubalgebra) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro χ
  rcases diagChar_cases χ with rfl | rfl
  · have hset : ({diagChar0} : Set (WeakDual.characterSpace ℂ diagSubalgebra)) =
        {ψ | ψ ⟨E00, rfl, rfl⟩ ≠ 0} := by
      ext ψ
      rcases diagChar_cases ψ with rfl | rfl <;>
        simp [diagChar0_apply, diagChar1_apply, E00, diagChar0_ne_diagChar1.symm]
    rw [hset]
    exact IsOpen.preimage
      ((WeakDual.eval_continuous (𝕜 := ℂ) (⟨E00, rfl, rfl⟩ : diagSubalgebra)).comp
        continuous_subtype_val)
      isOpen_ne
  · have hset : ({diagChar1} : Set (WeakDual.characterSpace ℂ diagSubalgebra)) =
        {ψ | ψ ⟨E11, rfl, rfl⟩ ≠ 0} := by
      ext ψ
      rcases diagChar_cases ψ with rfl | rfl <;>
        simp [diagChar0_apply, diagChar1_apply, E11, diagChar0_ne_diagChar1]
    rw [hset]
    exact IsOpen.preimage
      ((WeakDual.eval_continuous (𝕜 := ℂ) (⟨E11, rfl, rfl⟩ : diagSubalgebra)).comp
        continuous_subtype_val)
      isOpen_ne

/-- Swap involution `χ₀ ↔ χ₁` on the 2-point Gelfand spectrum of `diagSubalgebra`. -/
def diagCharSwap (χ : WeakDual.characterSpace ℂ diagSubalgebra) :
    WeakDual.characterSpace ℂ diagSubalgebra :=
  if χ = diagChar0 then diagChar1 else diagChar0

@[simp] lemma diagCharSwap_0 : diagCharSwap diagChar0 = diagChar1 := by
  simp [diagCharSwap]

@[simp] lemma diagCharSwap_1 : diagCharSwap diagChar1 = diagChar0 := by
  simp [diagCharSwap, diagChar0_ne_diagChar1.symm]

lemma diagCharSwap_involutive : Function.Involutive diagCharSwap := by
  intro χ
  rcases diagChar_cases χ with rfl | rfl <;> simp

/-- Every normalizer `n ∈ N_{M₂(ℂ)}(A_diag)` is either diagonal or anti-diagonal. -/
lemma diagNormalizer_dichotomy (n : CartanNormalizer M2C diagSubalgebra) :
    (n.val 0 1 = 0 ∧ n.val 1 0 = 0) ∨ (n.val 0 0 = 0 ∧ n.val 1 1 = 0) := by
  have h1 := (n.normalizer.2 E00 ⟨rfl, rfl⟩).1
  have h2 := (n.normalizer.2 E11 ⟨rfl, rfl⟩).1
  have h3 := (n.normalizer.1 E00 ⟨rfl, rfl⟩).1
  have h4 := (n.normalizer.1 E11 ⟨rfl, rfl⟩).1
  simp only [E00, E11, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    mul_zero, zero_mul, add_zero, zero_add, mul_one] at h1 h2 h3 h4
  have hc1 : n.val 0 0 = 0 ∨ n.val 0 1 = 0 := by
    rcases mul_eq_zero.mp h1 with h00 | h01
    · exact Or.inl (star_eq_zero.mp h00)
    · exact Or.inr h01
  have hc2 : n.val 1 0 = 0 ∨ n.val 1 1 = 0 := by
    rcases mul_eq_zero.mp h2 with h10 | h11
    · exact Or.inl (star_eq_zero.mp h10)
    · exact Or.inr h11
  have hc3 : n.val 0 0 = 0 ∨ n.val 1 0 = 0 := by
    rcases mul_eq_zero.mp h3 with h00 | h10
    · exact Or.inl h00
    · exact Or.inr (star_eq_zero.mp h10)
  have hc4 : n.val 0 1 = 0 ∨ n.val 1 1 = 0 := by
    rcases mul_eq_zero.mp h4 with h01 | h11
    · exact Or.inl h01
    · exact Or.inr (star_eq_zero.mp h11)
  by_cases h01 : n.val 0 1 = 0
  · by_cases h10 : n.val 1 0 = 0
    · exact Or.inl ⟨h01, h10⟩
    · exact Or.inr ⟨hc3.resolve_right h10, hc2.resolve_left h10⟩
  · exact Or.inr ⟨hc1.resolve_right h01, hc4.resolve_left h01⟩

/-- Full pseudogroup on a discrete space (coincides with the Weyl pseudogroup `{id, swap}`
restricted to open subsets on the 2-point spectrum of `diagSubalgebra`). -/
def fullDiscretePseudogroup (X : Type*) [TopologicalSpace X] : PartialHomeoPseudogroup X :=
  PartialHomeoPseudogroup.mk
    Set.univ
    trivial
    (fun _ _ => trivial)
    (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => trivial)

/-- Genuine intertwining `WeylPseudogroupData` for `(M₂(ℂ), diagSubalgebra)`:
diagonal normalizers fix `{χ₀, χ₁}` on their support, while anti-diagonal
normalizers (`E₀₁`, `E₁₀`, `σₓ`) swap `χ₀ ↔ χ₁` (`α_{E₀₁}(χ₁) = χ₀`). -/
def diagM2WeylPseudogroupData :
    WeylPseudogroupData M2C diagSubalgebra diagCStarCartanPairM2.closed :=
  WeylPseudogroupData.mk
    (fullDiscretePseudogroup (WeakDual.characterSpace ℂ diagSubalgebra))
    (fun n =>
      let _ := diagCharSpace_discreteTopology
      let src : Set (WeakDual.characterSpace ℂ diagSubalgebra) :=
        {χ | χ ⟨star n.val * n.val, by simpa using n.normalizer.2 1 (one_mem diagSubalgebra)⟩ ≠ 0}
      let tgt : Set (WeakDual.characterSpace ℂ diagSubalgebra) :=
        {χ | χ ⟨n.val * star n.val, by simpa using n.normalizer.1 1 (one_mem diagSubalgebra)⟩ ≠ 0}
      let f : WeakDual.characterSpace ℂ diagSubalgebra → WeakDual.characterSpace ℂ diagSubalgebra :=
        fun χ => if n.val 0 1 = 0 ∧ n.val 1 0 = 0 then χ else diagCharSwap χ
      { toFun := f
        invFun := f
        source := src
        target := tgt
        map_source' := by
          intro χ hχ
          rcases diagNormalizer_dichotomy n with ⟨h01, h10⟩ | ⟨h00, h11⟩
          · have hf : f χ = χ := by simp [f, h01, h10]
            change f χ ∈ tgt
            rw [hf]
            rcases diagChar_cases χ with rfl | rfl
            · simp [src, tgt, diagChar0_apply, Matrix.mul_apply, Matrix.star_apply,
                Fin.sum_univ_two, h01, h10] at hχ ⊢
              exact hχ
            · simp [src, tgt, diagChar1_apply, Matrix.mul_apply, Matrix.star_apply,
                Fin.sum_univ_two, h01, h10] at hχ ⊢
              exact hχ
          · by_cases hdiag : n.val 0 1 = 0 ∧ n.val 1 0 = 0
            · have hf : f χ = χ := by simp [f, hdiag]
              change f χ ∈ tgt
              rw [hf]
              rcases diagChar_cases χ with rfl | rfl
              · simp [src, diagChar0_apply, Matrix.mul_apply, Matrix.star_apply,
                  Fin.sum_univ_two, h00, hdiag.2] at hχ
              · simp [src, diagChar1_apply, Matrix.mul_apply, Matrix.star_apply,
                  Fin.sum_univ_two, h11, hdiag.1] at hχ
            · have hf : f χ = diagCharSwap χ := by simp [f, hdiag]
              change f χ ∈ tgt
              rw [hf]
              rcases diagChar_cases χ with rfl | rfl
              · simp only [diagCharSwap_0]
                simp [src, tgt, diagChar0_apply, diagChar1_apply, Matrix.mul_apply,
                  Matrix.star_apply, Fin.sum_univ_two, h00, h11] at hχ ⊢
                exact hχ
              · simp only [diagCharSwap_1]
                simp [src, tgt, diagChar0_apply, diagChar1_apply, Matrix.mul_apply,
                  Matrix.star_apply, Fin.sum_univ_two, h00, h11] at hχ ⊢
                exact hχ
        map_target' := by
          intro χ hχ
          rcases diagNormalizer_dichotomy n with ⟨h01, h10⟩ | ⟨h00, h11⟩
          · have hf : f χ = χ := by simp [f, h01, h10]
            change f χ ∈ src
            rw [hf]
            rcases diagChar_cases χ with rfl | rfl
            · simp [src, tgt, diagChar0_apply, Matrix.mul_apply, Matrix.star_apply,
                Fin.sum_univ_two, h01, h10] at hχ ⊢
              exact hχ
            · simp [src, tgt, diagChar1_apply, Matrix.mul_apply, Matrix.star_apply,
                Fin.sum_univ_two, h01, h10] at hχ ⊢
              exact hχ
          · by_cases hdiag : n.val 0 1 = 0 ∧ n.val 1 0 = 0
            · have hf : f χ = χ := by simp [f, hdiag]
              change f χ ∈ src
              rw [hf]
              rcases diagChar_cases χ with rfl | rfl
              · simp [tgt, diagChar0_apply, Matrix.mul_apply, Matrix.star_apply,
                  Fin.sum_univ_two, h00, hdiag.1] at hχ
              · simp [tgt, diagChar1_apply, Matrix.mul_apply, Matrix.star_apply,
                  Fin.sum_univ_two, h11, hdiag.2] at hχ
            · have hf : f χ = diagCharSwap χ := by simp [f, hdiag]
              change f χ ∈ src
              rw [hf]
              rcases diagChar_cases χ with rfl | rfl
              · simp only [diagCharSwap_0]
                simp [src, tgt, diagChar0_apply, diagChar1_apply, Matrix.mul_apply,
                  Matrix.star_apply, Fin.sum_univ_two, h00, h11] at hχ ⊢
                exact hχ
              · simp only [diagCharSwap_1]
                simp [src, tgt, diagChar0_apply, diagChar1_apply, Matrix.mul_apply,
                  Matrix.star_apply, Fin.sum_univ_two, h00, h11] at hχ ⊢
                exact hχ
        left_inv' := fun χ _ => by
          by_cases hdiag : n.val 0 1 = 0 ∧ n.val 1 0 = 0
          · simp [f, hdiag]
          · simp [f, hdiag, diagCharSwap_involutive χ]
        right_inv' := fun χ _ => by
          by_cases hdiag : n.val 0 1 = 0 ∧ n.val 1 0 = 0
          · simp [f, hdiag]
          · simp [f, hdiag, diagCharSwap_involutive χ]
        open_source := isOpen_discrete _
        open_target := isOpen_discrete _
        continuousOn_toFun := continuous_of_discreteTopology.continuousOn
        continuousOn_invFun := continuous_of_discreteTopology.continuousOn })
    (fun _ => Set.mem_univ _)
    (by
      have hdiag : (1 : CartanNormalizer M2C diagSubalgebra).val 0 1 = 0 ∧
          (1 : CartanNormalizer M2C diagSubalgebra).val 1 0 = 0 := ⟨rfl, rfl⟩
      ext χ
      · simp [hdiag]
      · simp [hdiag]
      · simp only [OpenPartialHomeomorph.refl_source,
          Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        have hone : (⟨star (1 : CartanNormalizer M2C diagSubalgebra).val *
            (1 : CartanNormalizer M2C diagSubalgebra).val, by
              simpa using (1 : CartanNormalizer M2C diagSubalgebra).normalizer.2 1
                (one_mem diagSubalgebra)⟩ : diagSubalgebra) = 1 := by
          ext1; change star (1 : M2C) * (1 : M2C) = 1; simp
        rw [hone, map_one]
        exact one_ne_zero)
    (fun n χ => Iff.rfl)
    (fun n a χ _ => by
      rcases diagNormalizer_dichotomy n with ⟨h01, h10⟩ | ⟨h00, h11⟩
      · have hf : (if n.val 0 1 = 0 ∧ n.val 1 0 = 0 then χ else diagCharSwap χ) = χ := by
          simp [h01, h10]
        change χ ⟨star n.val * a.val * n.val, n.normalizer.2 a.val a.2⟩ =
          (if n.val 0 1 = 0 ∧ n.val 1 0 = 0 then χ else diagCharSwap χ) a *
            χ ⟨star n.val * n.val, _⟩
        rw [hf]
        rcases diagChar_cases χ with rfl | rfl
        · simp [diagChar0_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
            h10, a.2.1]
          ring
        · simp [diagChar1_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
            h01, a.2.2]
          ring
      · by_cases hdiag : n.val 0 1 = 0 ∧ n.val 1 0 = 0
        · change χ ⟨star n.val * a.val * n.val, n.normalizer.2 a.val a.2⟩ =
            (if n.val 0 1 = 0 ∧ n.val 1 0 = 0 then χ else diagCharSwap χ) a *
              χ ⟨star n.val * n.val, _⟩
          simp only [hdiag]
          rcases diagChar_cases χ with rfl | rfl
          · simp [diagChar0_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
              h00, hdiag.2]
          · simp [diagChar1_apply, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two,
              h11, hdiag.1]
        · change χ ⟨star n.val * a.val * n.val, n.normalizer.2 a.val a.2⟩ =
            (if n.val 0 1 = 0 ∧ n.val 1 0 = 0 then χ else diagCharSwap χ) a *
              χ ⟨star n.val * n.val, _⟩
          simp only [hdiag]
          rcases diagChar_cases χ with rfl | rfl
          · simp [diagChar0_apply, diagChar1_apply, diagCharSwap_0, Matrix.mul_apply,
              Matrix.star_apply, Fin.sum_univ_two, h00, a.2.2]
            ring
          · simp [diagChar0_apply, diagChar1_apply, diagCharSwap_1, Matrix.mul_apply,
              Matrix.star_apply, Fin.sum_univ_two, h11, a.2.1]
            ring)

/-- Non-triviality theorem: in `diagM2WeylPseudogroupData`, the off-diagonal normalizer
`E₀₁` has `χ₁` in its source domain and swaps `χ₁ ↦ χ₀ ≠ χ₁`. -/
theorem diagM2WeylPseudogroupData_E01_swaps :
    let nE01 : CartanNormalizer M2C diagSubalgebra := ⟨E01, e01_normalizer_diag⟩
    diagChar1 ∈ (diagM2WeylPseudogroupData.action nE01).source ∧
      diagM2WeylPseudogroupData.action nE01 diagChar1 = diagChar0 ∧
      (diagM2WeylPseudogroupData.action nE01 diagChar1) ⟨E00, rfl, rfl⟩ = 1 ∧
      diagChar1 ⟨E00, rfl, rfl⟩ = 0 ∧
      diagM2WeylPseudogroupData.action nE01 diagChar1 ≠ diagChar1 := by
  let nE01 : CartanNormalizer M2C diagSubalgebra := ⟨E01, e01_normalizer_diag⟩
  have hnot : ¬ (E01 0 1 = 0 ∧ E01 1 0 = 0) := by
    intro h
    have h01 := h.1
    norm_num [E01] at h01
  have hsrc : diagChar1 ∈ (diagM2WeylPseudogroupData.action nE01).source := by
    rw [diagM2WeylPseudogroupData.action_dom]
    simp [nE01, CartanNormalizer.val, diagChar1_apply, E01, Matrix.mul_apply, Matrix.star_apply,
      Fin.sum_univ_two]
  have hact : diagM2WeylPseudogroupData.action nE01 diagChar1 = diagChar0 := by
    change (if nE01.val 0 1 = 0 ∧ nE01.val 1 0 = 0 then diagChar1 else diagCharSwap diagChar1) =
      diagChar0
    simp [nE01, CartanNormalizer.val, hnot]
  refine ⟨hsrc, hact, ?_, ?_, ?_⟩
  · rw [hact]; simp [diagChar0_apply, E00]
  · simp [diagChar1_apply, E00]
  · rw [hact]; exact diagChar0_ne_diagChar1

/-- Concrete `WeylGroupoidTwist` witness for `diagCStarCartanPairM2` using the
genuine swap-action `diagM2WeylPseudogroupData` (T17). -/
def diagM2WeylGroupoidTwist : WeylGroupoidTwist M2C diagCStarCartanPairM2 :=
  WeylGroupoidTwist.mk
    diagM2WeylPseudogroupData
    (EtaleHausdorffGroupoid.mk
       ⊥
       (@DiscreteTopology.toT2Space _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl))
       ⊥
       (@DiscreteTopology.toT2Space _ ⊥ (@DiscreteTopology.mk _ ⊥ rfl))
       (let _ : TopologicalSpace (GermObj diagM2WeylPseudogroupData.pseudogroup) := ⊥
        let _ : TopologicalSpace (Σ x y : GermObj diagM2WeylPseudogroupData.pseudogroup, x ⟶ y) := ⊥
        let _ : DiscreteTopology (GermObj diagM2WeylPseudogroupData.pseudogroup) := ⟨rfl⟩
        let _ : DiscreteTopology (Σ x y : GermObj diagM2WeylPseudogroupData.pseudogroup, x ⟶ y) := ⟨rfl⟩
        discrete_isLocalHomeomorph fun γ : (Σ x y : GermObj diagM2WeylPseudogroupData.pseudogroup, x ⟶ y) => γ.1)
       (let _ : TopologicalSpace (GermObj diagM2WeylPseudogroupData.pseudogroup) := ⊥
        let _ : TopologicalSpace (Σ x y : GermObj diagM2WeylPseudogroupData.pseudogroup, x ⟶ y) := ⊥
        let _ : DiscreteTopology (GermObj diagM2WeylPseudogroupData.pseudogroup) := ⟨rfl⟩
        let _ : DiscreteTopology (Σ x y : GermObj diagM2WeylPseudogroupData.pseudogroup, x ⟶ y) := ⟨rfl⟩
        discrete_isLocalHomeomorph fun γ : (Σ x y : GermObj diagM2WeylPseudogroupData.pseudogroup, x ⟶ y) => γ.2.1)
       (by
         let _ : TopologicalSpace (GermObj diagM2WeylPseudogroupData.pseudogroup) := ⊥
         have hdense : {x : GermObj diagM2WeylPseudogroupData.pseudogroup | Subsingleton (x ⟶ x)} = Set.univ := by
           ext x
           simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
           refine ⟨fun f g => ?_⟩
           refine Quotient.inductionOn₂ f g fun r₁ r₂ => Quotient.sound ?_
           let _ : DiscreteTopology (WeakDual.characterSpace ℂ diagSubalgebra) :=
             diagCharSpace_discreteTopology
           refine ⟨{x.point}, isOpen_discrete {x.point}, Set.mem_singleton x.point, ?_, ?_⟩
           · intro z hz
             rcases Set.mem_singleton_iff.mp hz with rfl
             exact ⟨r₁.mem_source, r₂.mem_source⟩
           · intro z hz
             rcases Set.mem_singleton_iff.mp hz with rfl
             exact r₁.map_eq.trans r₂.map_eq.symm
         change Dense {x : GermObj diagM2WeylPseudogroupData.pseudogroup | Subsingleton (x ⟶ x)}
         rw [hdense]
         exact dense_univ))
    (trivialCentralCircleTwist _)

/-- The germ groupoid of `diagM2WeylGroupoidTwist` has a genuine off-diagonal arrow
`χ₁ ⟶ χ₀` induced by `E₀₁`, realizing the 2-point pair groupoid. -/
theorem diagM2WeylGroupoidTwist_nonempty_offdiag_hom :
    Nonempty ((GermObj.mk diagChar1 :
        GermObj diagM2WeylGroupoidTwist.pseudogroupData.pseudogroup) ⟶
      GermObj.mk diagChar0) := by
  let nE01 : CartanNormalizer M2C diagSubalgebra := ⟨E01, e01_normalizer_diag⟩
  have h := diagM2WeylPseudogroupData_E01_swaps
  exact ⟨Quotient.mk'
    (GermRep.mk
      (diagM2WeylPseudogroupData.action nE01)
      (diagM2WeylPseudogroupData.action_mem nE01)
      h.1
      h.2.1)⟩

def diagM2CStarReconstructionContract :
    CStarCartanReconstructionContract M2C diagCStarCartanPairM2 :=
  CStarCartanReconstructionContract.mk
    diagM2WeylGroupoidTwist
    M2C
    inferInstance
    diagSubalgebra
    (StarAlgEquiv.refl ℂ M2C)
    (fun _ => Iff.rfl)

def diagM2WStarReconstructionContract :
    WStarCartanReconstructionContract diagWStarCartanPairM2 :=
  WStarCartanReconstructionContract.mk
    H2C
    inferInstance
    inferInstance
    inferInstance
    fullVNAH2
    diagVNAH2
    (fun _ _ => trivial)
    (StarAlgEquiv.refl ℂ fullVNAH2.toStarSubalgebra)
    (fun _ => Iff.rfl)

end ConcreteM2Witnesses

/-! =========================================================================
    6. Separation Theorems (`G3b` vs `G1`, `G2`, and Nontrivial-Isotropy Groupoids)
    ========================================================================= -/

section SeparationTheorems

open CategoryTheory
open scoped Matrix.Norms.L2Operator

/-- Rational `3-4-5` unitary in `M₂(ℂ)`. -/
def u345 : M2C := (1 / 5 : ℂ) • Matrix.of ![![3, -4], ![4, 3]]

/-- Rank-one projection `u345 * E₀₀ * star u345 = (1/25) • ![![9, 12], ![12, 16]]`. -/
def p345 : M2C := u345 * E00 * star u345

/-- Partial isometry `v345 = u345 * E₀₀` mapping `E₀₀` to `p345`. -/
def v345 : M2C := u345 * E00

theorem u345_unitary : u345 ∈ unitary M2C := by
  rw [Unitary.mem_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [u345, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Matrix.one_apply, ↓reduceIte] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [u345, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue, smul_eq_mul, Matrix.one_apply, ↓reduceIte] <;>
      norm_num

theorem p345_isStarProjection : IsStarProjection p345 := by
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [p345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] <;>
      norm_num
  · change star p345 = p345
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [p345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] <;>
      norm_num

theorem p345_not_mem_diagSubalgebra : p345 ∉ diagSubalgebra := by
  intro hp
  have h01 := hp.1
  simp only [p345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] at h01
  norm_num at h01

theorem p345_not_mem_flipSubalgebra : p345 ∉ flipSubalgebra := by
  intro hp
  have h00 := hp.1
  simp only [p345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
    Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] at h00
  norm_num at h00

/-- Separation between `G1` (`StarProjectionUnitaryActionGroupoid`) and `G3b`:
`u345` is a genuine unitary groupoid arrow in `G1` acting on `IsStarProjection E₀₀`,
yet `u345 ∉ N(diagSubalgebra)` and `u345 · E₀₀ · u345* ∉ diagSubalgebra`. -/
theorem u345_not_normalizer_diag :
    u345 ∈ unitary M2C ∧
      IsStarProjection (InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid.conjugate M2C
        ⟨u345, u345_unitary⟩
        ⟨E00, ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.mul_apply, Fin.sum_univ_two],
               by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.star_apply]⟩⟩).1 ∧
      ¬ IsNormalizer diagSubalgebra u345 := by
  refine ⟨u345_unitary, ?_, ?_⟩
  · simpa [InfoGeometry.Categorical.StarProjectionUnitaryActionGroupoid.conjugate, p345] using
      p345_isStarProjection
  · intro hn
    have hmem : u345 * E00 * star u345 ∈ diagSubalgebra := hn.1 E00 ⟨rfl, rfl⟩
    exact p345_not_mem_diagSubalgebra hmem

/-- Separation between `G2` (`PartialIsometryGroupoid`) and `G3b`:
`v345 = u345 * E₀₀` is a genuine `PartialIsometryGroupoid.Arrow` from `E₀₀` to `p345`,
yet `¬ IsPartialIsometryNormalizer diagSubalgebra v345`. -/
theorem v345_arrow_not_pin_diag :
    Nonempty (InfoGeometry.Categorical.PartialIsometryGroupoid.Arrow
      (⟨E00, ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.mul_apply, Fin.sum_univ_two],
             by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.star_apply]⟩⟩ :
        InfoGeometry.Categorical.PartialIsometryGroupoid.Projection M2C)
      ⟨p345, p345_isStarProjection⟩) ∧
      ¬ IsPartialIsometryNormalizer diagSubalgebra v345 := by
  refine ⟨⟨⟨v345, ?_, ?_, ?_⟩⟩, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [v345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [InfoGeometry.Algebra.NonCommutativity.sourceProjection,
        v345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] <;>
      norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [InfoGeometry.Algebra.NonCommutativity.rangeProjection,
        p345, v345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
        Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] <;>
      norm_num
  · intro hv
    have hv_eq : v345 * star v345 = p345 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [p345, v345, u345, E00, Matrix.mul_apply, Matrix.star_apply, Matrix.smul_apply,
          Matrix.of_apply, Fin.sum_univ_two, Fin.isValue, smul_eq_mul] <;>
        norm_num
    exact p345_not_mem_diagSubalgebra (hv_eq ▸ hv.2.2.1)

/-- In any equivalence-relation groupoid (every hom-set is a subsingleton), every
isotropy morphism `γ : x ⟶ x` equals `𝟙 x`. -/
theorem equivRelation_isotropy_trivial {G : Type*} [CategoryTheory.Groupoid G]
    (hRel : ∀ x y : G, Subsingleton (x ⟶ y)) (x : G) (γ : x ⟶ x) :
    γ = 𝟙 x :=
  (hRel x x).elim γ (𝟙 x)

/-- Nontrivial-isotropy discrete groupoid `BZ₂ = SingleObj (Multiplicative (ZMod 2))`
separating genuine measured groupoids (`chakraborty_2410.15147`) from principal
Cartan equivalence relations. -/
theorem nontrivialIsotropyGroupoid_not_equivRelation :
    ∃ (x : CategoryTheory.SingleObj (Multiplicative (ZMod 2))) (γ : x ⟶ x),
      γ ≠ 𝟙 x := by
  refine ⟨CategoryTheory.SingleObj.star _, Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
  intro h
  have h1 : (1 : ZMod 2) = 0 := h
  norm_num at h1

end SeparationTheorems

/-! =========================================================================
    7. Bridge from `MeasuredGroupoidCocycle` (`G3a`) to `CartanWeylGroupoid` (`G3b`)
    ========================================================================= -/

section MeasuredGroupoidBridge

open InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle
open scoped ComplexInnerProductSpace

/-- Every countable discrete measured equivalence relation `(R, σ)` with positive
point masses yields a W*-MASA pair `(W*(R, σ), diagonalCartanSubalgebra R)` (`G3a ↔ G3b`). -/
theorem measuredGroupoidIsWStarMASA
    (R : CountableMeasuredEquivRelation.{0}) [Countable R.X] [MeasurableSingletonClass R.X]
    (hμ_pos : ∀ x : R.X, 0 < R.μ {x}) (σ : NormalizedGroupoidTwoCocycle R) :
    IsWStarMASA (feldmanMooreVonNeumannAlgebra R σ) (diagonalCartanSubalgebra R) :=
  ⟨diagonalCartanSubalgebra_le_feldmanMoore R σ,
    fun a ha b hb => diagonalCartanSubalgebra_abelian R a ha b hb,
    fun T hTM hTA => diagonalCartanSubalgebra_masa R hμ_pos σ T hTM hTA⟩

/-- Canonical `WStarNormalConditionalExpectation` from `W*(R, σ)` onto the diagonal
Cartan MASA `diagonalCartanSubalgebra R` built from `diagCondExpOp` (`G3a ↔ G3b`). -/
private lemma measuredGroupoidWStarCondExp_wot
    (R : CountableMeasuredEquivRelation.{0}) [Countable R.X] [MeasurableSingletonClass R.X]
    (hμ_pos : ∀ x : R.X, 0 < R.μ {x}) (σ : NormalizedGroupoidTwoCocycle R)
    (x : ℕ → (feldmanMooreVonNeumannAlgebra R σ).toStarSubalgebra)
    (u : (feldmanMooreVonNeumannAlgebra R σ).toStarSubalgebra)
    (hWOT : ∀ ξ η : L2R R, Filter.Tendsto (fun i => inner ℂ ξ ((x i : L2R R →L[ℂ] L2R R) η))
      Filter.atTop (nhds (inner ℂ ξ ((u : L2R R →L[ℂ] L2R R) η))))
    (ξ η : L2R R) :
    Filter.Tendsto (fun i => inner ℂ ξ (diagCondExpOp R hμ_pos (x i).1 η))
      Filter.atTop (nhds (inner ℂ ξ (diagCondExpOp R hμ_pos u.1 η))) := by
  have hPoint : ∀ η0 : L2R R, ∃ Cη : ℝ, ∀ i : ℕ,
      ‖(x i : L2R R →L[ℂ] L2R R) η0‖ ≤ Cη := by
    intro η0
    let g : ℕ → L2R R →L[ℂ] ℂ :=
      fun i => InnerProductSpace.toDual ℂ (L2R R) ((x i : L2R R →L[ℂ] L2R R) η0)
    have hg_bdd : ∀ ξ0 : L2R R, ∃ Cξ : ℝ, ∀ i : ℕ, ‖g i ξ0‖ ≤ Cξ := by
      intro ξ0
      have hconv : Filter.Tendsto (fun i => g i ξ0) Filter.atTop
          (nhds (starRingEnd ℂ (inner ℂ ξ0 ((u : L2R R →L[ℂ] L2R R) η0)))) := by
        have h1 : (fun i => g i ξ0) =
            fun i => starRingEnd ℂ (inner ℂ ξ0 ((x i : L2R R →L[ℂ] L2R R) η0)) := by
          funext i
          change inner ℂ ((x i : L2R R →L[ℂ] L2R R) η0) ξ0 = _
          exact (inner_conj_symm _ _).symm
        rw [h1]
        exact (continuous_star.tendsto _).comp (hWOT ξ0 η0)
      obtain ⟨R0, hR0⟩ := (Metric.isBounded_range_of_tendsto _ hconv).subset_closedBall 0
      refine ⟨max R0 0, fun i => ?_⟩
      have hi : dist (g i ξ0) 0 ≤ R0 := hR0 (Set.mem_range_self i)
      rw [dist_zero_right] at hi
      exact hi.trans (le_max_left _ _)
    obtain ⟨Cη, hCη⟩ := banach_steinhaus hg_bdd
    refine ⟨Cη, fun i => ?_⟩
    simpa [g, LinearIsometryEquiv.norm_map] using hCη i
  obtain ⟨C, hC⟩ := banach_steinhaus (g := fun i => (x i : L2R R →L[ℂ] L2R R)) hPoint
  let F : ℕ → RelPair R.rel → ℂ := fun i p =>
    inner ℂ ((ξ : RelPair R.rel → ℂ) p)
      ((diagCondExpOp R hμ_pos (x i).1 η : RelPair R.rel → ℂ) p)
  let fLim : RelPair R.rel → ℂ := fun p =>
    inner ℂ ((ξ : RelPair R.rel → ℂ) p)
      ((diagCondExpOp R hμ_pos u.1 η : RelPair R.rel → ℂ) p)
  have hF_meas : ∀ i : ℕ, MeasureTheory.AEStronglyMeasurable (F i) R.νR := fun i =>
    (MeasureTheory.L2.integrable_inner ξ (diagCondExpOp R hμ_pos (x i).1 η)).aestronglyMeasurable
  have hbound_int : MeasureTheory.Integrable (fun p : RelPair R.rel =>
      C * ‖inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)‖) R.νR := by
    have h0 : MeasureTheory.Integrable
        (fun p : RelPair R.rel => inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)) R.νR :=
      MeasureTheory.L2.integrable_inner ξ η
    exact MeasureTheory.Integrable.const_mul (MeasureTheory.Integrable.norm h0) C
  have h_ae_eq : ∀ i : ℕ, ∀ᵐ p ∂ R.νR,
      (diagCondExpOp R hμ_pos (x i).1 η : RelPair R.rel → ℂ) p =
        diagCondExpFun R (x i).1 p.1.1 * (η : RelPair R.rel → ℂ) p := fun i => by
    filter_upwards [diagMulOp_apply_ae R (diagCondExpLinfty R hμ_pos (x i).1) η] with p hp
    change (diagMulOp R (diagCondExpLinfty R hμ_pos (x i).1) η : RelPair R.rel → ℂ) p = _
    rw [hp, diagCondExpLinfty_apply R hμ_pos (x i).1 p.1.1]
  have h_ae_u : ∀ᵐ p ∂ R.νR,
      (diagCondExpOp R hμ_pos u.1 η : RelPair R.rel → ℂ) p =
        diagCondExpFun R u.1 p.1.1 * (η : RelPair R.rel → ℂ) p := by
    filter_upwards [diagMulOp_apply_ae R (diagCondExpLinfty R hμ_pos u.1) η] with p hp
    change (diagMulOp R (diagCondExpLinfty R hμ_pos u.1) η : RelPair R.rel → ℂ) p = _
    rw [hp, diagCondExpLinfty_apply R hμ_pos u.1 p.1.1]
  have hinner_mul : ∀ a b c : ℂ, inner ℂ a (b * c) = b * inner ℂ a c := by
    intro a b c
    simp only [RCLike.inner_apply]
    ring
  have hF_bound : ∀ i : ℕ, ∀ᵐ p ∂ R.νR,
      ‖F i p‖ ≤ C * ‖inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)‖ := by
    intro i
    filter_upwards [h_ae_eq i] with p hp
    dsimp only [F]
    rw [hp, hinner_mul]
    have hc : ‖diagCondExpFun R (x i).1 p.1.1‖ ≤ C :=
      (diagCondExpFun_bound R hμ_pos (x i).1 p.1.1).trans (hC i)
    calc
      ‖diagCondExpFun R (x i).1 p.1.1 *
          inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)‖
        = ‖diagCondExpFun R (x i).1 p.1.1‖ *
            ‖inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)‖ := norm_mul _ _
      _ ≤ C * ‖inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)‖ :=
            mul_le_mul_of_nonneg_right hc (norm_nonneg _)
  have hF_lim : ∀ᵐ p ∂ R.νR, Filter.Tendsto (fun i => F i p) Filter.atTop (nhds (fLim p)) := by
    filter_upwards [MeasureTheory.ae_all_iff.mpr h_ae_eq, h_ae_u] with p hp_all hpu
    have hfun_lim : Filter.Tendsto (fun i => diagCondExpFun R (x i).1 p.1.1) Filter.atTop
        (nhds (diagCondExpFun R u.1 p.1.1)) := by
      let bx := basisVec R ⟨(p.1.1, p.1.1), R.equiv.refl p.1.1⟩
      exact (hWOT bx bx).div_const (R.μ.real {p.1.1} : ℂ)
    have h_eq_fun : (fun i => F i p) =
        fun i => diagCondExpFun R (x i).1 p.1.1 *
          inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p) := by
      funext i
      dsimp only [F]
      rw [hp_all i, hinner_mul]
    have h_eq_u : fLim p = diagCondExpFun R u.1 p.1.1 *
        inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p) := by
      dsimp only [fLim]
      rw [hpu, hinner_mul]
    rw [h_eq_fun, h_eq_u]
    exact hfun_lim.mul_const _
  have hint_lim := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun p => C * ‖inner ℂ ((ξ : RelPair R.rel → ℂ) p) ((η : RelPair R.rel → ℂ) p)‖)
    hF_meas hbound_int hF_bound hF_lim
  simpa [F, fLim, MeasureTheory.L2.inner_def] using hint_lim

noncomputable def measuredGroupoidWStarCondExp
    (R : CountableMeasuredEquivRelation.{0}) [Countable R.X] [MeasurableSingletonClass R.X]
    (hμ_pos : ∀ x : R.X, 0 < R.μ {x}) (σ : NormalizedGroupoidTwoCocycle R) :
    WStarNormalConditionalExpectation (feldmanMooreVonNeumannAlgebra R σ)
      (diagonalCartanSubalgebra R) (diagonalCartanSubalgebra_le_feldmanMoore R σ) :=
  WStarNormalConditionalExpectation.mk
    { toFun := fun T => ⟨diagCondExpOp R hμ_pos T.1, diagCondExpOp_mem_diagonal R hμ_pos T.1⟩
      map_add' := fun S T => Subtype.ext (diagCondExpOp_add R hμ_pos S.1 T.1)
      map_smul' := fun c T => Subtype.ext (diagCondExpOp_smul R hμ_pos c T.1) }
    (Subtype.ext (diagCondExpOp_one R hμ_pos))
    (fun T => Subtype.ext (diagCondExpOp_star R hμ_pos T.1))
    (fun a => by
      obtain ⟨g, hg⟩ := (mem_diagonalCartanSubalgebra_iff_exists_diagMulOp R hμ_pos a.1).mp a.2
      ext1
      change diagCondExpOp R hμ_pos a.1 = a.1
      rw [hg]
      exact diagCondExpOp_diag R hμ_pos g)
    (fun a T => Subtype.ext (diagCondExpOp_bimodule_left R hμ_pos a.2 T.1))
    (fun T a => Subtype.ext (diagCondExpOp_bimodule_right R hμ_pos T.1 a.2))
    (fun T hx => by
      have hmem : star T.1 * T.1 ∈ feldmanMooreVonNeumannAlgebra R σ := mul_mem (star_mem T.2) T.2
      have hpos : (star T.1 * T.1 : L2R R →L[ℂ] L2R R).IsPositive := by
        rw [ContinuousLinearMap.isPositive_def']
        refine ⟨IsSelfAdjoint.star_mul_self T.1, fun η => ?_⟩
        change Complex.re (inner ℂ ((star T.1 * T.1) η) η) ≥ 0
        have hadj : ContinuousLinearMap.adjoint T.1 = star T.1 :=
          (ContinuousLinearMap.star_eq_adjoint T.1).symm
        have hre : Complex.re (inner ℂ ((star T.1 * T.1) η) η) = ‖T.1 η‖ ^ 2 := by
          calc
            Complex.re (inner ℂ ((star T.1 * T.1) η) η)
              = Complex.re (inner ℂ ((ContinuousLinearMap.adjoint T.1) (T.1 η)) η) := by
                  rw [hadj]; rfl
            _ = Complex.re (inner ℂ (T.1 η) (T.1 η)) := by
                  rw [ContinuousLinearMap.adjoint_inner_left]
            _ = ‖T.1 η‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T.1 η)
        rw [hre]
        exact sq_nonneg _
      have hzero : star T.1 * T.1 = 0 :=
        diagCondExpOp_faithful R hμ_pos σ hmem hpos (congrArg Subtype.val hx)
      ext1
      apply ContinuousLinearMap.ext
      intro η
      have hnorm : ‖T.1 η‖ ^ 2 = 0 := by
        have h1 : Complex.re (inner ℂ η ((star T.1 * T.1) η)) = ‖T.1 η‖ ^ 2 := by
          have hadj : ContinuousLinearMap.adjoint T.1 = star T.1 :=
            (ContinuousLinearMap.star_eq_adjoint T.1).symm
          calc
            Complex.re (inner ℂ η ((star T.1 * T.1) η))
              = Complex.re (inner ℂ η ((ContinuousLinearMap.adjoint T.1) (T.1 η))) := by
                  rw [hadj]; rfl
            _ = Complex.re (inner ℂ (T.1 η) (T.1 η)) := by
                  rw [ContinuousLinearMap.adjoint_inner_right]
            _ = ‖T.1 η‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) (T.1 η)
        rw [← h1, hzero]
        simp
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
    (fun T hT => diagCondExpOp_isPositive R hμ_pos hT)
    (fun x u hWOT ξ η => measuredGroupoidWStarCondExp_wot R hμ_pos σ x u hWOT ξ η)

private lemma twoPoint_mu_pos (i : twoPointNonUnimodularRelation.X) :
    0 < twoPointNonUnimodularRelation.μ {i} :=
  twoPointNonUnimodular_classificationPackage.muPos i

local instance twoPointCountable : Countable twoPointNonUnimodularRelation.X :=
  inferInstanceAs (Countable (Fin 2))

local instance twoPointMeasSingleton : MeasurableSingletonClass twoPointNonUnimodularRelation.X :=
  inferInstanceAs (MeasurableSingletonClass (Fin 2))

local instance twoPointFintype : Fintype twoPointNonUnimodularRelation.X :=
  inferInstanceAs (Fintype (Fin 2))

private lemma twoPoint_singlePair_star (x y : twoPointNonUnimodularRelation.X) :
    leftElementaryOp twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial =
    star (leftElementaryOp twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial) := by
  let σ0 := trivialTwoCocycle twoPointNonUnimodularRelation
  let e : Fin 2 → Fin 2 → TwistedConvolutionAlgebra twoPointNonUnimodularRelation σ0 :=
    fun a b => TwistedConvolutionAlgebra.mk (singlePairKernel twoPointNonUnimodularRelation a b trivial)
  have hst : e y x = star (e x y) := by
    apply TwistedConvolutionAlgebra.ext
    ext p
    rcases p with ⟨⟨i, j⟩, h⟩
    change (singlePairKernel twoPointNonUnimodularRelation y x trivial).toFun ⟨(i, j), h⟩ =
      (TwistedRelationKernel.twistedInvolution σ0
        (singlePairKernel twoPointNonUnimodularRelation x y trivial)).toFun ⟨(i, j), h⟩
    rw [TwistedRelationKernel.twistedInvolution_apply]
    have hσ1 : ∀ t, ((σ0.toFun t : Circle) : ℂ) = 1 := fun _ => rfl
    rw [hσ1, one_mul]
    change (if (i, j) = (y, x) then (1 : ℂ) else 0) =
      star (if (j, i) = (x, y) then (1 : ℂ) else 0)
    by_cases hiy : i = y <;> by_cases hjx : j = x <;> simp [hiy, hjx]
  exact (congrArg (leftRegularRep twoPointNonUnimodularRelation σ0) hst).trans (map_star _ _)

private lemma twoPoint_singlePair_mul (x y u w : twoPointNonUnimodularRelation.X) :
    leftElementaryOp twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
    leftElementaryOp twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation) u w trivial =
    if y = u then
      leftElementaryOp twoPointNonUnimodularRelation
        (trivialTwoCocycle twoPointNonUnimodularRelation) x w trivial
    else 0 := by
  let e : twoPointNonUnimodularRelation.X → twoPointNonUnimodularRelation.X →
      TwistedConvolutionAlgebra twoPointNonUnimodularRelation
        (trivialTwoCocycle twoPointNonUnimodularRelation) :=
    fun a b => TwistedConvolutionAlgebra.mk (singlePairKernel twoPointNonUnimodularRelation a b trivial)
  have hsp : ∀ (a b : twoPointNonUnimodularRelation.X)
      (p : RelPair twoPointNonUnimodularRelation.rel),
      (singlePairKernel twoPointNonUnimodularRelation a b trivial).toFun p =
        if p.1 = (a, b) then 1 else 0 := fun _ _ _ => rfl
  have hmul : e x y * e u w = if y = u then e x w else 0 := by
    apply TwistedConvolutionAlgebra.ext
    ext p
    rcases p with ⟨⟨i, j⟩, h⟩
    change ∑' z : twoPointNonUnimodularRelation.X,
      (if _ : twoPointNonUnimodularRelation.rel i z then
        if _ : twoPointNonUnimodularRelation.rel z j then
          (singlePairKernel twoPointNonUnimodularRelation x y trivial).toFun ⟨(i, z), trivial⟩ *
            (singlePairKernel twoPointNonUnimodularRelation u w trivial).toFun ⟨(z, j), trivial⟩ *
            (((trivialTwoCocycle twoPointNonUnimodularRelation).toFun
              ⟨(i, z, j), trivial, trivial⟩ : Circle) : ℂ)
        else 0 else 0) = _
    by_cases hyu : y = u
    · subst hyu
      simp only [↓reduceIte]
      rw [tsum_eq_single y]
      · split_ifs with h1 h2
        · rw [hsp, hsp,
            show (((trivialTwoCocycle twoPointNonUnimodularRelation).toFun
              ⟨(i, y, j), trivial, trivial⟩ : Circle) : ℂ) = 1 from rfl, mul_one]
          change (if (i, y) = (x, y) then (1 : ℂ) else 0) *
              (if (y, j) = (y, w) then (1 : ℂ) else 0) =
            if (i, j) = (x, w) then (1 : ℂ) else 0
          by_cases hix : i = x <;> by_cases hjw : j = w <;> simp [hix, hjw]
        · exact absurd (trivial : twoPointNonUnimodularRelation.rel y j) h2
        · exact absurd (trivial : twoPointNonUnimodularRelation.rel i y) h1
      · intro z hz
        split_ifs with h1 h2
        · rw [hsp, hsp]
          simp [hz]
        · rfl
        · rfl
    · simp only [hyu, ↓reduceIte]
      have h0 : ∀ z : twoPointNonUnimodularRelation.X,
          (if _ : twoPointNonUnimodularRelation.rel i z then
            if _ : twoPointNonUnimodularRelation.rel z j then
              (singlePairKernel twoPointNonUnimodularRelation x y trivial).toFun ⟨(i, z), trivial⟩ *
                (singlePairKernel twoPointNonUnimodularRelation u w trivial).toFun ⟨(z, j), trivial⟩ *
                (((trivialTwoCocycle twoPointNonUnimodularRelation).toFun
                  ⟨(i, z, j), trivial, trivial⟩ : Circle) : ℂ)
            else 0 else 0) = 0 := by
        intro z
        split_ifs with h1 h2
        · rw [hsp, hsp]
          by_cases hzy : z = y
          · subst hzy; simp [hyu]
          · simp [hzy]
        · rfl
        · rfl
      simp_rw [h0]
      exact tsum_zero
  have hL : ∀ a b,
      leftElementaryOp twoPointNonUnimodularRelation
        (trivialTwoCocycle twoPointNonUnimodularRelation) a b trivial =
      leftRegularRep twoPointNonUnimodularRelation
        (trivialTwoCocycle twoPointNonUnimodularRelation) (e a b) :=
    fun _ _ => rfl
  by_cases hyu : y = u
  · subst hyu
    simp only [↓reduceIte]
    rw [hL, hL, hL]
    have hm : e x y * e y w = e x w := by simpa using hmul
    exact (map_mul (leftRegularRep twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation)) (e x y) (e y w)).symm.trans
      (congrArg (leftRegularRep twoPointNonUnimodularRelation
        (trivialTwoCocycle twoPointNonUnimodularRelation)) hm)
  · simp only [hyu, ↓reduceIte]
    rw [hL, hL]
    have hm : e x y * e u w = 0 := by simpa [hyu] using hmul
    exact (map_mul (leftRegularRep twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation)) (e x y) (e u w)).symm.trans
      ((congrArg (leftRegularRep twoPointNonUnimodularRelation
        (trivialTwoCocycle twoPointNonUnimodularRelation)) hm).trans (map_zero _))

private lemma twoPoint_singlePair_diag (x : twoPointNonUnimodularRelation.X) :
    leftElementaryOp twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial =
    diagMulOp twoPointNonUnimodularRelation (indLinfty twoPointNonUnimodularRelation x) := by
  let σ0 := trivialTwoCocycle twoPointNonUnimodularRelation
  rw [← leftRegularOp_diagKernel_eq_diagMulOp twoPointNonUnimodularRelation σ0
    (indLinfty twoPointNonUnimodularRelation x)]
  refine congrArg (leftRegularOp twoPointNonUnimodularRelation σ0) ?_
  ext p
  change (if p.1 = (x, x) then (1 : ℂ) else 0) =
    if p.1.1 = p.1.2 then
      if twoPointNonUnimodularRelation.μ {p.1.1} = 0 then 0
      else (indLinfty twoPointNonUnimodularRelation x : twoPointNonUnimodularRelation.X → ℂ) p.1.1
    else 0
  rw [indLinfty_apply_of_pos twoPointNonUnimodularRelation twoPoint_mu_pos x p.1.1]
  have hμne : twoPointNonUnimodularRelation.μ {p.1.1} ≠ 0 := (twoPoint_mu_pos p.1.1).ne'
  simp only [hμne, ↓reduceIte]
  by_cases hp1 : p.1.1 = x <;> by_cases hp2 : p.1.2 = x
  · have hpeq : p.1 = (x, x) := Prod.ext hp1 hp2
    simp only [hpeq, ↓reduceIte]
  · have hpne : p.1 ≠ (x, x) := fun h => hp2 (congrArg Prod.snd h)
    have hndiag : p.1.1 ≠ p.1.2 := fun h => hp2 (h.symm.trans hp1)
    simp only [hpne, hndiag, ↓reduceIte]
  · have hpne : p.1 ≠ (x, x) := fun h => hp1 (congrArg Prod.fst h)
    have hndiag : p.1.1 ≠ p.1.2 := fun h => hp1 (h.trans hp2)
    simp only [hpne, hndiag, ↓reduceIte]
  · have hpne : p.1 ≠ (x, x) := fun h => hp1 (congrArg Prod.fst h)
    simp only [hpne, hp1, ↓reduceIte, ite_self]

/-- Constructive non-unimodular W*-Cartan pair `(W*(R, 1), A_diag)` built from
`MeasuredGroupoidCocycle.twoPointNonUnimodularRelation` (`G3a ↔ G3b`). -/
noncomputable def twoPointNonUnimodular_wStarCartanPair :
    WStarCartanPair (L2R twoPointNonUnimodularRelation) :=
  WStarCartanPair.mk
    (feldmanMooreVonNeumannAlgebra twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation))
    (diagonalCartanSubalgebra twoPointNonUnimodularRelation)
    (diagonalCartanSubalgebra_le_feldmanMoore twoPointNonUnimodularRelation
      (trivialTwoCocycle twoPointNonUnimodularRelation))
    (fun a ha b hb => diagonalCartanSubalgebra_abelian twoPointNonUnimodularRelation a ha b hb)
    (measuredGroupoidIsWStarMASA twoPointNonUnimodularRelation
      twoPoint_mu_pos (trivialTwoCocycle twoPointNonUnimodularRelation))
    (by
      let σ0 := trivialTwoCocycle twoPointNonUnimodularRelation
      let M := feldmanMooreVonNeumannAlgebra twoPointNonUnimodularRelation σ0
      let A := diagonalCartanSubalgebra twoPointNonUnimodularRelation
      let VSet : Set (L2R twoPointNonUnimodularRelation →L[ℂ] L2R twoPointNonUnimodularRelation) :=
        {v | v ∈ M ∧ IsPartialIsometryNormalizer A.toStarSubalgebra v}
      have hVStar : VSet ∪ star VSet = VSet := by
        refine Set.union_eq_left.mpr fun v hv => ?_
        have hsv : star v ∈ VSet := Set.mem_star.mp hv
        rw [← star_star v]
        exact ⟨star_mem hsv.1, pin_star hsv.2⟩
      refine Set.Subset.antisymm ?_ ?_
      · have hle : doubleCommutantVNA (L2R twoPointNonUnimodularRelation) VSet ≤ M :=
          doubleCommutantVNA_le_of_subset VSet M fun _ hv => hv.1
        intro T hT
        change T ∈ Set.centralizer (Set.centralizer VSet) at hT
        rw [← hVStar, ← StarSubalgebra.coe_centralizer_centralizer (R := ℂ) (s := VSet)] at hT
        exact hle hT
      · intro T hTM
        have hdiag_smul : ∀ (f : InfoGeometry.OperatorAlgebra.ComplexBoundedOperators.L2Multiplier.Linftyc
            twoPointNonUnimodularRelation.X twoPointNonUnimodularRelation.μ)
            (z : twoPointNonUnimodularRelation.X),
            diagMulOp twoPointNonUnimodularRelation f *
              leftElementaryOp twoPointNonUnimodularRelation
                (trivialTwoCocycle twoPointNonUnimodularRelation) z z trivial =
              ((f : twoPointNonUnimodularRelation.X → ℂ) z) •
                leftElementaryOp twoPointNonUnimodularRelation
                  (trivialTwoCocycle twoPointNonUnimodularRelation) z z trivial := by
          intro f z
          rw [twoPoint_singlePair_diag z]
          apply ContinuousLinearMap.ext
          intro ξ
          rw [smul_apply]
          apply MeasureTheory.Lp.ext
          have hi := diagMulOp_apply_ae twoPointNonUnimodularRelation
            (indLinfty twoPointNonUnimodularRelation z) ξ
          have hf := diagMulOp_apply_ae twoPointNonUnimodularRelation f
            (diagMulOp twoPointNonUnimodularRelation
              (indLinfty twoPointNonUnimodularRelation z) ξ)
          have hsm := MeasureTheory.Lp.coeFn_smul ((f : twoPointNonUnimodularRelation.X → ℂ) z)
            (diagMulOp twoPointNonUnimodularRelation
              (indLinfty twoPointNonUnimodularRelation z) ξ)
          filter_upwards [hi, hf, hsm] with p hpi hpf hpsm
          change (diagMulOp twoPointNonUnimodularRelation f
            (diagMulOp twoPointNonUnimodularRelation _ ξ) : RelPair _ → ℂ) p = _
          rw [hpf, hpsm, Pi.smul_apply, smul_eq_mul, hpi,
            indLinfty_apply_of_pos twoPointNonUnimodularRelation twoPoint_mu_pos]
          by_cases hpz : p.1.1 = z
          · simp [hpz]
          · simp [hpz]
        have hv_pin : ∀ x y : twoPointNonUnimodularRelation.X,
            leftElementaryOp twoPointNonUnimodularRelation
              (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial ∈ VSet := by
          intro x y
          refine ⟨leftRegularOp_mem_feldmanMoore twoPointNonUnimodularRelation
            (trivialTwoCocycle twoPointNonUnimodularRelation) _, ?_⟩
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [← twoPoint_singlePair_star x y, twoPoint_singlePair_mul]
            simp only [↓reduceIte]
            rw [twoPoint_singlePair_mul]
            simp only [↓reduceIte]
          · rw [← twoPoint_singlePair_star x y, twoPoint_singlePair_mul]
            simp only [↓reduceIte]
            rw [twoPoint_singlePair_diag y]
            exact diagMulOp_mem_diagonalCartan twoPointNonUnimodularRelation _
          · rw [← twoPoint_singlePair_star x y, twoPoint_singlePair_mul]
            simp only [↓reduceIte]
            rw [twoPoint_singlePair_diag x]
            exact diagMulOp_mem_diagonalCartan twoPointNonUnimodularRelation _
          · refine ⟨fun a ha => ?_, fun a ha => ?_⟩
            · obtain ⟨f, rfl⟩ := (mem_diagonalCartanSubalgebra_iff_exists_diagMulOp
                twoPointNonUnimodularRelation twoPoint_mu_pos a).mp ha
              rw [← twoPoint_singlePair_star x y]
              have hcalc :
                  leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
                      diagMulOp twoPointNonUnimodularRelation f *
                      leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial =
                    ((f : twoPointNonUnimodularRelation.X → ℂ) y) •
                      diagMulOp twoPointNonUnimodularRelation
                        (indLinfty twoPointNonUnimodularRelation x) := by
                calc
                  leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
                      diagMulOp twoPointNonUnimodularRelation f *
                      leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial
                    = (leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y y trivial) *
                        diagMulOp twoPointNonUnimodularRelation f *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial := by
                          rw [twoPoint_singlePair_mul]; simp only [↓reduceIte]
                  _ = leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
                        (leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y y trivial *
                          diagMulOp twoPointNonUnimodularRelation f) *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial := by
                          simp only [mul_assoc]
                  _ = leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
                        (diagMulOp twoPointNonUnimodularRelation f *
                          leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) y y trivial) *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial := by
                          have hcomm : leftElementaryOp twoPointNonUnimodularRelation
                                (trivialTwoCocycle twoPointNonUnimodularRelation) y y trivial *
                              diagMulOp twoPointNonUnimodularRelation f =
                              diagMulOp twoPointNonUnimodularRelation f *
                              leftElementaryOp twoPointNonUnimodularRelation
                                (trivialTwoCocycle twoPointNonUnimodularRelation) y y trivial := by
                            rw [twoPoint_singlePair_diag y]
                            exact diagMulOp_comm twoPointNonUnimodularRelation _ f
                          rw [hcomm]
                  _ = ((f : twoPointNonUnimodularRelation.X → ℂ) y) •
                        (leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial *
                          leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) y y trivial *
                          leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial) := by
                          rw [hdiag_smul f y, mul_smul_comm, smul_mul_assoc]
                  _ = ((f : twoPointNonUnimodularRelation.X → ℂ) y) •
                        diagMulOp twoPointNonUnimodularRelation
                          (indLinfty twoPointNonUnimodularRelation x) := by
                          rw [twoPoint_singlePair_mul]
                          simp only [↓reduceIte]
                          rw [twoPoint_singlePair_mul]
                          simp only [↓reduceIte]
                          rw [twoPoint_singlePair_diag x]
              rw [hcalc]
              exact A.toStarSubalgebra.smul_mem
                (diagMulOp_mem_diagonalCartan twoPointNonUnimodularRelation _) _
            · obtain ⟨f, rfl⟩ := (mem_diagonalCartanSubalgebra_iff_exists_diagMulOp
                twoPointNonUnimodularRelation twoPoint_mu_pos a).mp ha
              rw [← twoPoint_singlePair_star x y]
              have hcalc :
                  leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial *
                      diagMulOp twoPointNonUnimodularRelation f *
                      leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial =
                    ((f : twoPointNonUnimodularRelation.X → ℂ) x) •
                      diagMulOp twoPointNonUnimodularRelation
                        (indLinfty twoPointNonUnimodularRelation y) := by
                calc
                  leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial *
                      diagMulOp twoPointNonUnimodularRelation f *
                      leftElementaryOp twoPointNonUnimodularRelation
                        (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial
                    = (leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial) *
                        diagMulOp twoPointNonUnimodularRelation f *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial := by
                          rw [twoPoint_singlePair_mul]; simp only [↓reduceIte]
                  _ = leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial *
                        (leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial *
                          diagMulOp twoPointNonUnimodularRelation f) *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial := by
                          simp only [mul_assoc]
                  _ = leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial *
                        (diagMulOp twoPointNonUnimodularRelation f *
                          leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial) *
                        leftElementaryOp twoPointNonUnimodularRelation
                          (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial := by
                          have hcomm : leftElementaryOp twoPointNonUnimodularRelation
                                (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial *
                              diagMulOp twoPointNonUnimodularRelation f =
                              diagMulOp twoPointNonUnimodularRelation f *
                              leftElementaryOp twoPointNonUnimodularRelation
                                (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial := by
                            rw [twoPoint_singlePair_diag x]
                            exact diagMulOp_comm twoPointNonUnimodularRelation _ f
                          rw [hcomm]
                  _ = ((f : twoPointNonUnimodularRelation.X → ℂ) x) •
                        (leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) y x trivial *
                          leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) x x trivial *
                          leftElementaryOp twoPointNonUnimodularRelation
                            (trivialTwoCocycle twoPointNonUnimodularRelation) x y trivial) := by
                          rw [hdiag_smul f x, mul_smul_comm, smul_mul_assoc]
                  _ = ((f : twoPointNonUnimodularRelation.X → ℂ) x) •
                        diagMulOp twoPointNonUnimodularRelation
                          (indLinfty twoPointNonUnimodularRelation y) := by
                          rw [twoPoint_singlePair_mul]
                          simp only [↓reduceIte]
                          rw [twoPoint_singlePair_mul]
                          simp only [↓reduceIte]
                          rw [twoPoint_singlePair_diag y]
              rw [hcalc]
              exact A.toStarSubalgebra.smul_mem
                (diagMulOp_mem_diagonalCartan twoPointNonUnimodularRelation _) _
        have hM_le : M ≤ doubleCommutantVNA (L2R twoPointNonUnimodularRelation) VSet := by
          refine doubleCommutantVNA_le_of_subset _ _ ?_
          rintro _ ⟨a, rfl⟩
          have ha_decomp : a = ∑ x : twoPointNonUnimodularRelation.X,
              ∑ y : twoPointNonUnimodularRelation.X,
                a.1.toFun ⟨(x, y), trivial⟩ •
                  TwistedConvolutionAlgebra.mk
                    (singlePairKernel twoPointNonUnimodularRelation x y trivial) := by
            apply TwistedConvolutionAlgebra.ext
            ext p
            rcases p with ⟨⟨i, j⟩, h⟩
            change a.1.toFun ⟨(i, j), h⟩ = ∑ x : twoPointNonUnimodularRelation.X,
              ∑ y : twoPointNonUnimodularRelation.X,
                a.1.toFun ⟨(x, y), trivial⟩ *
                  (singlePairKernel twoPointNonUnimodularRelation x y trivial).toFun ⟨(i, j), h⟩
            rw [Finset.sum_eq_single i
              (fun x _ hxi => Finset.sum_eq_zero fun y _ => by
                change a.1.toFun ⟨(x, y), trivial⟩ * (if (i, j) = (x, y) then (1 : ℂ) else 0) = 0
                simp [hxi.symm])
              (fun hi => absurd (Finset.mem_univ i) hi),
              Finset.sum_eq_single j
              (fun y _ hyj => by
                change a.1.toFun ⟨(i, y), trivial⟩ * (if (i, j) = (i, y) then (1 : ℂ) else 0) = 0
                simp [hyj.symm])
              (fun hj => absurd (Finset.mem_univ j) hj)]
            change a.1.toFun ⟨(i, j), h⟩ =
              a.1.toFun ⟨(i, j), trivial⟩ * (if (i, j) = (i, j) then (1 : ℂ) else 0)
            simp
          have hrep_eq : leftRegularRep twoPointNonUnimodularRelation σ0 a =
              ∑ x : twoPointNonUnimodularRelation.X, ∑ y : twoPointNonUnimodularRelation.X,
                a.1.toFun ⟨(x, y), trivial⟩ •
                  leftElementaryOp twoPointNonUnimodularRelation σ0 x y trivial := by
            conv_lhs => rw [ha_decomp]
            simp only [map_sum, map_smul]
            rfl
          rw [hrep_eq]
          refine sum_mem fun x _ => sum_mem fun y _ =>
            (doubleCommutantVNA (L2R twoPointNonUnimodularRelation) VSet).toStarSubalgebra.smul_mem
              (mem_doubleCommutantVNA_of_mem (hv_pin x y)) _
        have hmem : T ∈ (doubleCommutantVNA (L2R twoPointNonUnimodularRelation) VSet : Set _) :=
          hM_le hTM
        change T ∈ ((StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ VSet :
          Set (L2R twoPointNonUnimodularRelation →L[ℂ] L2R twoPointNonUnimodularRelation)) :
          StarSubalgebra ℂ _) : Set _) at hmem
        rw [StarSubalgebra.coe_centralizer_centralizer, hVStar] at hmem
        exact hmem)
    (measuredGroupoidWStarCondExp twoPointNonUnimodularRelation
      twoPoint_mu_pos (trivialTwoCocycle twoPointNonUnimodularRelation))

/-- Constructive `WStarCartanReconstructionContract` realizing the Feldman–Moore II
Cartan pair `twoPointNonUnimodular_wStarCartanPair` directly as a W*-Cartan model (`G3a ↔ G3b`). -/
noncomputable def twoPointNonUnimodular_wStarReconstructionContract :
    WStarCartanReconstructionContract twoPointNonUnimodular_wStarCartanPair :=
  WStarCartanReconstructionContract.mk
    (L2R twoPointNonUnimodularRelation)
    inferInstance
    inferInstance
    inferInstance
    twoPointNonUnimodular_wStarCartanPair.M
    twoPointNonUnimodular_wStarCartanPair.A
    twoPointNonUnimodular_wStarCartanPair.le
    (StarAlgEquiv.refl ℂ twoPointNonUnimodular_wStarCartanPair.M.toStarSubalgebra)
    (fun _ => Iff.rfl)

end MeasuredGroupoidBridge

/-! =========================================================================
    8. Gate 2.5 Zero-Binder Witnesses (OpenGauss T17)
    ========================================================================= -/

section Gate25Witnesses

open scoped Matrix.Norms.L2Operator

/-- Zero-binder witness for `CartanNormalizer` (OpenGauss T17). -/
def diagM2OneCartanNormalizer : CartanNormalizer M2C diagSubalgebra := 1

/-- Zero-binder witness for `NormalizerInverseSemigroup` (OpenGauss T17). -/
def diagM2OnePIN : NormalizerInverseSemigroup M2C diagSubalgebra diagSubalgebra_abelian := 1

/-- Zero-binder witness for `PartialHomeoPseudogroup` (OpenGauss T17). -/
def unitPartialHomeoPseudogroup : PartialHomeoPseudogroup PUnit := trivialPseudogroup PUnit

/-- Zero-binder witness for `GermObj` (OpenGauss T17). -/
def unitGermObj : GermObj (trivialPseudogroup PUnit) := ⟨()⟩

/-- Zero-binder witness for `TwistObj` (OpenGauss T17). -/
def unitTwistObj : TwistObj PUnit := ⟨()⟩

/-- Zero-binder witness for `CentralCircleTwist` (OpenGauss T17). -/
def unitCentralCircleTwist : CentralCircleTwist (CategoryTheory.Discrete PUnit) :=
  trivialCentralCircleTwist (CategoryTheory.Discrete PUnit)

end Gate25Witnesses

/-! =========================================================================
    9. Nontrivial `CentralCircleTwist` Witness (`kleinFourCentralCircleTwist`)
    ========================================================================= -/

section NontrivialCentralTwist

open CategoryTheory
open InfoGeometry.OperatorAlgebra.MeasuredGroupoidCocycle

private lemma kleinFourBichar_add_left (u₁ u₂ v : Fin 2 × Fin 2) :
    kleinFourBicharacter (u₁ + u₂) v =
      kleinFourBicharacter u₁ v * kleinFourBicharacter u₂ v := by
  fin_cases u₁ <;> fin_cases u₂ <;> fin_cases v <;> simp [kleinFourBicharacter]

private lemma kleinFourBichar_add_right (u v₁ v₂ : Fin 2 × Fin 2) :
    kleinFourBicharacter u (v₁ + v₂) =
      kleinFourBicharacter u v₁ * kleinFourBicharacter u v₂ := by
  fin_cases u <;> fin_cases v₁ <;> fin_cases v₂ <;> simp [kleinFourBicharacter]

private lemma kleinFourBichar_zero_left (v : Fin 2 × Fin 2) :
    kleinFourBicharacter (0 : Fin 2 × Fin 2) v = 1 := by
  fin_cases v <;> simp [kleinFourBicharacter]

private lemma kleinFourBichar_zero_right (u : Fin 2 × Fin 2) :
    kleinFourBicharacter u (0 : Fin 2 × Fin 2) = 1 := by
  fin_cases u <;> simp [kleinFourBicharacter]

private lemma fin2_neg_eq_self (x : Fin 2) : -x = x := by
  fin_cases x <;> decide

/-- Nontrivial central `Circle`-extension over the Klein-4 groupoid
`SingleObj (Multiplicative (Fin 2 × Fin 2))`, twisted by `kleinFourBicharacter`
(producing the Pauli/Heisenberg non-abelian central extension). -/
def kleinFourCentralCircleTwist :
    CentralCircleTwist (CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))) :=
  let G := CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))
  let instTwist : CategoryTheory.Groupoid.{0} (TwistObj G) :=
    { Hom := fun _ _ => (Fin 2 × Fin 2) × Circle
      id := fun _ => (0, 1)
      comp := fun a b => (a.1 + b.1, a.2 * b.2 * kleinFourBicharacter a.1 b.1)
      id_comp := fun a => Prod.ext (zero_add a.1) (by
        rw [one_mul, kleinFourBichar_zero_left, mul_one])
      comp_id := fun a => Prod.ext (add_zero a.1) (by
        rw [mul_one, kleinFourBichar_zero_right, mul_one])
      assoc := fun a b c => Prod.ext (add_assoc a.1 b.1 c.1) (by
        dsimp only
        rw [kleinFourBichar_add_left, kleinFourBichar_add_right]
        ac_rfl)
      inv := fun a => (-a.1, a.2⁻¹ * (kleinFourBicharacter a.1 (-a.1))⁻¹)
      inv_comp := fun a => Prod.ext (neg_add_cancel a.1) (by
        have hneg : (-a.1 : Fin 2 × Fin 2) = a.1 :=
          Prod.ext (fin2_neg_eq_self a.1.1) (fin2_neg_eq_self a.1.2)
        rw [hneg]
        calc
          a.2⁻¹ * (kleinFourBicharacter a.1 a.1)⁻¹ * a.2 * kleinFourBicharacter a.1 a.1
            = (a.2⁻¹ * a.2) * ((kleinFourBicharacter a.1 a.1)⁻¹ * kleinFourBicharacter a.1 a.1) := by
                ac_rfl
          _ = 1 := by simp)
      comp_inv := fun a => Prod.ext (add_neg_cancel a.1) (by
        calc
          a.2 * (a.2⁻¹ * (kleinFourBicharacter a.1 (-a.1))⁻¹) * kleinFourBicharacter a.1 (-a.1)
            = (a.2 * a.2⁻¹) *
                ((kleinFourBicharacter a.1 (-a.1))⁻¹ * kleinFourBicharacter a.1 (-a.1)) := by
                ac_rfl
          _ = 1 := by simp) }
  CentralCircleTwist.mk
    instTwist
    { obj := TwistObj.base
      map := fun {x y} (f : (Fin 2 × Fin 2) × Circle) =>
        (Multiplicative.ofAdd f.1 : x.base ⟶ y.base)
      map_id := fun _ => rfl
      map_comp := fun a b => by
        change Multiplicative.ofAdd (a.1 + b.1) =
          Multiplicative.ofAdd b.1 * Multiplicative.ofAdd a.1
        rw [add_comm a.1 b.1, ofAdd_add] }
    (fun _ => rfl)
    (fun {x y} f =>
      ⟨(Multiplicative.toAdd f, 1), by
        change f = CategoryTheory.eqToHom rfl ≫ f ≫ CategoryTheory.eqToHom rfl
        simp⟩)
    (fun _ =>
      { toFun := fun z => (0, z)
        map_one' := rfl
        map_mul' := fun z₁ z₂ => Prod.ext (zero_add 0).symm (by
          change (z₁ * z₂ : Circle) = z₁ * z₂ * kleinFourBicharacter 0 0
          rw [kleinFourBichar_zero_left, mul_one]) })
    (fun _ _ _ h => congrArg Prod.snd h)
    (fun _ _ => rfl)
    (fun z σ => Prod.ext
      (by change 0 + σ.1 = σ.1 + 0; simp)
      (by
        change z * σ.2 * kleinFourBicharacter 0 σ.1 = σ.2 * z * kleinFourBicharacter σ.1 0
        rw [kleinFourBichar_zero_left, kleinFourBichar_zero_right, mul_one, mul_one, mul_comm]))
    (fun _ σ h => by
      have h0 : σ.1 = 0 := by
        change Multiplicative.ofAdd σ.1 = (1 : Multiplicative (Fin 2 × Fin 2)) at h
        simpa using congrArg Multiplicative.toAdd h
      exact ⟨σ.2, Prod.ext h0 rfl⟩)

/-- Evaluating `twist_twoCocycle_of_section` on `kleinFourCentralCircleTwist` with the
canonical normalized section produces a genuinely nontrivial 2-cocycle (`c ≠ 1`,
explicitly `c (1, 0) (0, 1) = -1 ≠ 1`). -/
theorem kleinFourCentralCircleTwist_nontrivial_twoCocycle :
    letI : CategoryTheory.Groupoid
        (TwistObj (CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)))) :=
      kleinFourCentralCircleTwist.instTwistGroupoid
    let x0 : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)) :=
      CategoryTheory.SingleObj.star _
    let s : ∀ {x y : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
        (x ⟶ y) → (TwistObj.mk x ⟶ TwistObj.mk y) :=
      fun f => (Multiplicative.toAdd f, 1)
    ∃ c : ∀ {x y z : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
        (x ⟶ y) → (y ⟶ z) → Circle,
      (∀ {x y z}, ∀ (f : x ⟶ y) (g : y ⟶ z),
        kleinFourCentralCircleTwist.incl x (c f g) =
          s f ≫ s g ≫ CategoryTheory.Groupoid.inv (s (f ≫ g))) ∧
      (∀ {x y}, ∀ f : x ⟶ y, c (𝟙 x) f = 1) ∧
      (∀ {x y}, ∀ f : x ⟶ y, c f (𝟙 y) = 1) ∧
      (∀ {x y z w} (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
        c f g * c (f ≫ g) h = c f (g ≫ h) * c g h) ∧
      @c x0 x0 x0 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) = -1 ∧
      @c x0 x0 x0 (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) ≠ 1 := by
  let _ : CategoryTheory.Groupoid
      (TwistObj (CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)))) :=
    kleinFourCentralCircleTwist.instTwistGroupoid
  let x0 : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)) :=
    CategoryTheory.SingleObj.star _
  let s : ∀ {x y : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
      (x ⟶ y) → (TwistObj.mk x ⟶ TwistObj.mk y) :=
    fun f => (Multiplicative.toAdd f, 1)
  have hs_proj : ∀ {x y : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))}
      (f : x ⟶ y), kleinFourCentralCircleTwist.proj.map (s f) =
        CategoryTheory.eqToHom (kleinFourCentralCircleTwist.proj_obj ⟨x⟩) ≫ f ≫
          CategoryTheory.eqToHom ((kleinFourCentralCircleTwist.proj_obj ⟨y⟩).symm) := by
    intro x y f
    dsimp [s, kleinFourCentralCircleTwist, CentralCircleTwist.proj, CentralCircleTwist.mk]
    simp
  have hs_id : ∀ x, s (𝟙 x) = kleinFourCentralCircleTwist.incl x 1 := fun _ => rfl
  obtain ⟨c, hcob, h1, h2, h3⟩ :=
    twist_twoCocycle_of_section kleinFourCentralCircleTwist s hs_proj hs_id
  let u : x0 ⟶ x0 := Multiplicative.ofAdd (1, 0)
  let v : x0 ⟶ x0 := Multiplicative.ofAdd (0, 1)
  have hcob_uv := @hcob x0 x0 x0 u v
  have hval : @c x0 x0 x0 u v = (-1 : Circle) := by
    have hsu : s u = ((1, 0), 1) := rfl
    have hsv : s v = ((0, 1), 1) := rfl
    have hsuv : s (u ≫ v) = ((1, 1), 1) := by
      have huv1 : Multiplicative.toAdd (u ≫ v) = (1, 1) := by
        change Multiplicative.toAdd (Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0)) =
          (1, 1)
        rw [← ofAdd_add]
        ext <;> decide
      change (Multiplicative.toAdd (u ≫ v), 1) = (((1, 1), 1) : TwistObj.mk x0 ⟶ TwistObj.mk x0)
      rw [huv1]
      rfl
    let m11 : TwistObj.mk x0 ⟶ TwistObj.mk x0 := ((1, 1), 1)
    let m11_inv : TwistObj.mk x0 ⟶ TwistObj.mk x0 := ((1, 1), -1)
    let m01 : TwistObj.mk x0 ⟶ TwistObj.mk x0 := ((0, 1), 1)
    let m10 : TwistObj.mk x0 ⟶ TwistObj.mk x0 := ((1, 0), 1)
    let m10_inv : TwistObj.mk x0 ⟶ TwistObj.mk x0 := ((1, 0), -1)
    let m00_inv : TwistObj.mk x0 ⟶ TwistObj.mk x0 := ((0, 0), -1)
    have hinv : CategoryTheory.Groupoid.inv m11 = m11_inv := by
      change (-((1, 1) : Fin 2 × Fin 2),
        (1 : Circle)⁻¹ * (kleinFourBicharacter ((1, 1) : Fin 2 × Fin 2) (-((1, 1) : Fin 2 × Fin 2)))⁻¹) =
        (((1, 1) : Fin 2 × Fin 2), (-1 : Circle))
      have hneg11 : (-((1, 1) : Fin 2 × Fin 2)) = (1, 1) :=
        Prod.ext (fin2_neg_eq_self 1) (fin2_neg_eq_self 1)
      rw [hneg11]
      have hkb : kleinFourBicharacter (1, 1) (1, 1) = (-1 : Circle) := by simp [kleinFourBicharacter]
      rw [hkb]
      ext <;> simp
    have hstep1 : m01 ≫ m11_inv = m10_inv := by
      change (((0, 1) : Fin 2 × Fin 2) + (1, 1),
        (1 : Circle) * (-1) * kleinFourBicharacter (0, 1) (1, 1)) =
        (((1, 0) : Fin 2 × Fin 2), (-1 : Circle))
      have hadd : (((0, 1) : Fin 2 × Fin 2) + (1, 1)) = (1, 0) := Prod.ext (by decide) (by decide)
      have hkb : kleinFourBicharacter (0, 1) (1, 1) = (1 : Circle) := by simp [kleinFourBicharacter]
      rw [hadd, hkb]
      simp
    have hstep2 : m10 ≫ m10_inv = m00_inv := by
      change (((1, 0) : Fin 2 × Fin 2) + (1, 0),
        (1 : Circle) * (-1) * kleinFourBicharacter (1, 0) (1, 0)) =
        (((0, 0) : Fin 2 × Fin 2), (-1 : Circle))
      have hadd : (((1, 0) : Fin 2 × Fin 2) + (1, 0)) = (0, 0) := Prod.ext (by decide) (by decide)
      have hkb : kleinFourBicharacter (1, 0) (1, 0) = (1 : Circle) := by simp [kleinFourBicharacter]
      rw [hadd, hkb]
      simp
    have hsnd := congrArg Prod.snd hcob_uv
    rw [hsu, hsv, hsuv] at hsnd
    change @c x0 x0 x0 u v = (m10 ≫ m01 ≫ CategoryTheory.Groupoid.inv m11).2 at hsnd
    rw [hinv, hstep1, hstep2] at hsnd
    exact hsnd
  refine ⟨c, hcob, h1, h2, h3, hval, ?_⟩
  change @c x0 x0 x0 u v ≠ 1
  rw [hval]
  intro heq
  have hc : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg (fun z : Circle => (z : ℂ)) heq
  norm_num at hc

/-- Even stronger cohomological nontriviality: **every** normalized section `s` of
`kleinFourCentralCircleTwist` yields a non-trivial 2-cocycle (`c u v ≠ c v u`, hence `c ≠ 1`). -/
theorem kleinFourCentralCircleTwist_every_section_nontrivial :
    letI : CategoryTheory.Groupoid
        (TwistObj (CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)))) :=
      kleinFourCentralCircleTwist.instTwistGroupoid
    ∀ (s : ∀ {x y : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
        (x ⟶ y) → (TwistObj.mk x ⟶ TwistObj.mk y)),
      (∀ {x y} (f : x ⟶ y),
        kleinFourCentralCircleTwist.proj.map (s f) =
          CategoryTheory.eqToHom (kleinFourCentralCircleTwist.proj_obj ⟨x⟩) ≫ f ≫
            CategoryTheory.eqToHom ((kleinFourCentralCircleTwist.proj_obj ⟨y⟩).symm)) →
      (∀ x, s (𝟙 x) = kleinFourCentralCircleTwist.incl x 1) →
      ∃ c : ∀ {x y z : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2))},
          (x ⟶ y) → (y ⟶ z) → Circle,
        (∀ {x y z} (f : x ⟶ y) (g : y ⟶ z),
          kleinFourCentralCircleTwist.incl x (c f g) =
            s f ≫ s g ≫ CategoryTheory.Groupoid.inv (s (f ≫ g))) ∧
        (@c (CategoryTheory.SingleObj.star _) (CategoryTheory.SingleObj.star _)
            (CategoryTheory.SingleObj.star _)
            (Multiplicative.ofAdd (1, 0)) (Multiplicative.ofAdd (0, 1)) ≠ 1 ∨
         @c (CategoryTheory.SingleObj.star _) (CategoryTheory.SingleObj.star _)
            (CategoryTheory.SingleObj.star _)
            (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0)) ≠ 1) := by
  let _ : CategoryTheory.Groupoid
      (TwistObj (CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)))) :=
    kleinFourCentralCircleTwist.instTwistGroupoid
  let x0 : CategoryTheory.SingleObj (Multiplicative (Fin 2 × Fin 2)) :=
    CategoryTheory.SingleObj.star _
  intro s hs_proj hs_id
  obtain ⟨c, hcob, _, _, _⟩ :=
    twist_twoCocycle_of_section kleinFourCentralCircleTwist s hs_proj hs_id
  refine ⟨c, hcob, ?_⟩
  by_contra hboth
  rw [not_or, not_ne_iff, not_ne_iff] at hboth
  let u : x0 ⟶ x0 := Multiplicative.ofAdd (1, 0)
  let v : x0 ⟶ x0 := Multiplicative.ofAdd (0, 1)
  have hc1 : @c x0 x0 x0 u v = 1 := hboth.1
  have hc2 : @c x0 x0 x0 v u = 1 := hboth.2
  have h1 : @s x0 x0 u ≫ @s x0 x0 v = @s x0 x0 (u ≫ v) := by
    have h := @hcob x0 x0 x0 u v
    rw [hc1, map_one] at h
    have h' := congrArg (fun k => k ≫ @s x0 x0 (u ≫ v)) h
    simpa [CategoryTheory.Category.assoc, CategoryTheory.End.one_def] using h'.symm
  have h2 : @s x0 x0 v ≫ @s x0 x0 u = @s x0 x0 (v ≫ u) := by
    have h := @hcob x0 x0 x0 v u
    rw [hc2, map_one] at h
    have h' := congrArg (fun k => k ≫ @s x0 x0 (v ≫ u)) h
    simpa [CategoryTheory.Category.assoc, CategoryTheory.End.one_def] using h'.symm
  have huv_eq : (u ≫ v : x0 ⟶ x0) = v ≫ u := by
    change Multiplicative.ofAdd (0, 1) * Multiplicative.ofAdd (1, 0) =
      Multiplicative.ofAdd (1, 0) * Multiplicative.ofAdd (0, 1)
    rw [mul_comm]
  have hs_comm : @s x0 x0 u ≫ @s x0 x0 v = @s x0 x0 v ≫ @s x0 x0 u := by rw [h1, h2, huv_eq]
  have hpu : (@s x0 x0 u).1 = (1, 0) := by
    have hp := hs_proj u
    simpa [kleinFourCentralCircleTwist, CentralCircleTwist.proj, CentralCircleTwist.mk, u] using
      congrArg Multiplicative.toAdd hp
  have hpv : (@s x0 x0 v).1 = (0, 1) := by
    have hp := hs_proj v
    simpa [kleinFourCentralCircleTwist, CentralCircleTwist.proj, CentralCircleTwist.mk, v] using
      congrArg Multiplicative.toAdd hp
  have hsnd := congrArg Prod.snd hs_comm
  change (@s x0 x0 u).2 * (@s x0 x0 v).2 * kleinFourBicharacter (@s x0 x0 u).1 (@s x0 x0 v).1 =
    (@s x0 x0 v).2 * (@s x0 x0 u).2 * kleinFourBicharacter (@s x0 x0 v).1 (@s x0 x0 u).1 at hsnd
  rw [hpu, hpv] at hsnd
  have hb1 : kleinFourBicharacter (1, 0) (0, 1) = (-1 : Circle) := by simp [kleinFourBicharacter]
  have hb2 : kleinFourBicharacter (0, 1) (1, 0) = (1 : Circle) := by simp [kleinFourBicharacter]
  rw [hb1, hb2, mul_one, mul_comm (@s x0 x0 v).2 (@s x0 x0 u).2] at hsnd
  have hsnd' : (@s x0 x0 u).2 * (@s x0 x0 v).2 * (-1 : Circle) =
      (@s x0 x0 u).2 * (@s x0 x0 v).2 * 1 := by
    simpa [mul_one] using hsnd
  have hcancel := mul_left_cancel hsnd'
  have hc : ((-1 : Circle) : ℂ) = ((1 : Circle) : ℂ) := congrArg (fun z : Circle => (z : ℂ)) hcancel
  norm_num at hc

end NontrivialCentralTwist

end InfoGeometry.OperatorAlgebra.CartanWeylGroupoid

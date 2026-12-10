/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.GroupTheory.GroupAction.Basic
import InfoGeometry.Algebra.NonAssocDerivation
import InfoGeometry.Canonical.OperatorErlangenGaloisConnection
import InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum
import InfoGeometry.Modular.DualExponentialCommutatorBridge
import InfoGeometry.Modular.NoncommutativeRadonNikodymDLog
import InfoGeometry.Modular.SemidirectAutomorphismGroup

/-!
# Operatorial Killing Lie Subalgebras and Constructive Automorphism Erlangen Closure

This module implements the choice-free (`0 Classical.choice`) noncommutative infinitesimal and
group-theoretic Erlangen 2.0 closure for operator algebras `(A, ω, g)` over `[CommRing R] [Ring A]
[Algebra R A]`, together with commutative, inner-modular (`ad_K`), Galois-connection,
semidirect-group, Klein-conjugation, `Erlangen20Datum`, and noncommuting `2×2` matrix witnesses.

## Verified Constructive Obstructions and Replacements (`Lean v4.34.1`)

1. **Noncommutative derivations**: Mathlib's `Derivation R A A` requires `[CommSemiring A]`,
   and both `LieSubalgebra R (Derivation R A A)` and `Derivation.instLieRing` / `instLieAlgebra`
   pull `Classical.choice`. We preserve the genuine noncommutative `[Ring A]` carrier via
   `InfoGeometry.Algebra.NonAssocDerivation.derivations R A` (in `Module.End R A`), and provide a
   choice-free commutative `[CommRing A]` bridge via `commDerivationToNonAssoc` (`→ₗ[R]`),
   `commDerivationToNonAssoc_lie`, and standalone closure theorems `isOperatorialKillingField_*`.
2. **Linear-map subtraction and `⊤` subalgebra**: `LinearMap.map_sub` / `map_sub` and
   `(⊤ : Subalgebra R (Module.End R A))` (`Algebra.mem_top`) pull `Classical.choice`; we use
   `lin_map_sub_cf` (`sub_eq_add_neg`, `f.map_add`, `map_neg`) and `fullEndSubalgebra R A`.
3. **Lie closure and ordering**: `LieSubalgebra.lieSpan`, `LieSubalgebra.instLE` (`≤`), and
   `LieSubalgebra.lieSpan_le` pull `Classical.choice`; we provide `InductiveLieClosure`,
   `constructiveLieClosure`, and `constructiveLieClosure_subset` using `Set.Subset`.
4. **Subgroup closure and `le_inf_iff`**: `Subgroup.closure`, `Subgroup.closure_le`, and
   `le_inf_iff` pull `Classical.choice`; we provide `InductiveSubgroupClosure`,
   `constructiveSubgroupClosure`, `constructiveSubgroupClosure_le`, and conjunction statements
   `stateMetric_and_fixingSubgroup_iff`.
5. **Constructive `2×2` matrix carrier**: `CommRing ℚ` (`Rat.instCommRing`) and Mathlib's
   `Matrix.mul` / `Matrix.trace` pull `Classical.choice`; we define the constructive `2×2`
   matrix ring `Mat2 R` (`deriving Inhabited`) instantiated at `Mat2 ℤ` (`0 Classical.choice`).
-/

namespace InfoGeometry.OperatorAlgebra

-- ============================================================================
-- Section 1: Noncommutative [Ring A] Infinitesimal Layer + Commutative Bridge
-- ============================================================================

section NoncommutativeInfinitesimal

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

/-- Choice-free subtraction lemma for `R`-linear maps avoiding `LinearMap.map_sub`. -/
theorem lin_map_sub_cf {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (f : M →ₗ[R] N) (x y : M) :
    f (x - y) = f x - f y := by
  rw [sub_eq_add_neg, f.map_add, map_neg f y, ← sub_eq_add_neg]

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- An operatorial Killing field for a linear functional `ω : A →ₗ[R] R` and bilinear metric
`g : A →ₗ[R] A →ₗ[R] R` is a noncommutative derivation `δ` annihilating `ω` and skew-symmetric
for `g`. -/
def IsNCOperatorialKillingField
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) : Prop :=
  (∀ a : A, ω ((δ : Module.End R A) a) = 0) ∧
    (∀ x y : A, g ((δ : Module.End R A) x) y + g x ((δ : Module.End R A) y) = 0)

/-- The Lie subalgebra of noncommutative operatorial Killing derivations of `(A, ω, g)`. -/
def ncOperatorialKillingLieSubalgebra
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    LieSubalgebra R (InfoGeometry.Algebra.NonAssocDerivation.derivations R A) where
  carrier := { δ | IsNCOperatorialKillingField ω g δ }
  zero_mem' :=
    ⟨fun _ => by
      change ω (0 : A) = 0
      exact ω.map_zero,
     fun _ _ => by
      change g (0 : A) _ + g _ (0 : A) = 0
      rw [g.map_zero, LinearMap.zero_apply, (g _).map_zero, add_zero]⟩
  add_mem' := by
    rintro δ₁ δ₂ ⟨hω₁, hg₁⟩ ⟨hω₂, hg₂⟩
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω ((δ₁ : Module.End R A) a + (δ₂ : Module.End R A) a) = 0
      rw [ω.map_add, hω₁ a, hω₂ a, add_zero]
    · change g ((δ₁ : Module.End R A) x + (δ₂ : Module.End R A) x) y +
          g x ((δ₁ : Module.End R A) y + (δ₂ : Module.End R A) y) = 0
      rw [g.map_add, LinearMap.add_apply, (g x).map_add]
      calc
        (g ((δ₁ : Module.End R A) x) y + g ((δ₂ : Module.End R A) x) y) +
            (g x ((δ₁ : Module.End R A) y) + g x ((δ₂ : Module.End R A) y)) =
            (g ((δ₁ : Module.End R A) x) y + g x ((δ₁ : Module.End R A) y)) +
            (g ((δ₂ : Module.End R A) x) y + g x ((δ₂ : Module.End R A) y)) := by abel
        _ = 0 + 0 := by rw [hg₁ x y, hg₂ x y]
        _ = 0 := add_zero 0
  smul_mem' := by
    rintro c δ ⟨hω, hg⟩
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω (c • (δ : Module.End R A) a) = 0
      rw [ω.map_smul, hω a, smul_zero]
    · change g (c • (δ : Module.End R A) x) y + g x (c • (δ : Module.End R A) y) = 0
      rw [g.map_smul, LinearMap.smul_apply, (g x).map_smul, ← smul_add, hg x y, smul_zero]
  lie_mem' := by
    rintro δ₁ δ₂ ⟨hω₁, hg₁⟩ ⟨hω₂, hg₂⟩
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · change ω ((δ₁ : Module.End R A) ((δ₂ : Module.End R A) a) -
          (δ₂ : Module.End R A) ((δ₁ : Module.End R A) a)) = 0
      rw [lin_map_sub_cf, hω₁, hω₂, sub_self]
    · change g ((δ₁ : Module.End R A) ((δ₂ : Module.End R A) x) -
            (δ₂ : Module.End R A) ((δ₁ : Module.End R A) x)) y +
          g x ((δ₁ : Module.End R A) ((δ₂ : Module.End R A) y) -
            (δ₂ : Module.End R A) ((δ₁ : Module.End R A) y)) = 0
      rw [lin_map_sub_cf, LinearMap.sub_apply, lin_map_sub_cf]
      have ha : g ((δ₁ : Module.End R A) ((δ₂ : Module.End R A) x)) y =
          -g ((δ₂ : Module.End R A) x) ((δ₁ : Module.End R A) y) :=
        eq_neg_of_add_eq_zero_left (hg₁ ((δ₂ : Module.End R A) x) y)
      have hb : g ((δ₂ : Module.End R A) x) ((δ₁ : Module.End R A) y) =
          -g x ((δ₂ : Module.End R A) ((δ₁ : Module.End R A) y)) :=
        eq_neg_of_add_eq_zero_left (hg₂ x ((δ₁ : Module.End R A) y))
      have hc : g ((δ₂ : Module.End R A) ((δ₁ : Module.End R A) x)) y =
          -g ((δ₁ : Module.End R A) x) ((δ₂ : Module.End R A) y) :=
        eq_neg_of_add_eq_zero_left (hg₂ ((δ₁ : Module.End R A) x) y)
      have hd : g ((δ₁ : Module.End R A) x) ((δ₂ : Module.End R A) y) =
          -g x ((δ₁ : Module.End R A) ((δ₂ : Module.End R A) y)) :=
        eq_neg_of_add_eq_zero_left (hg₁ x ((δ₂ : Module.End R A) y))
      rw [ha, hb, hc, hd]
      abel

@[simp]
theorem mem_ncOperatorialKillingLieSubalgebra_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) :
    δ ∈ ncOperatorialKillingLieSubalgebra ω g ↔ IsNCOperatorialKillingField ω g δ :=
  Iff.rfl

/-- Choice-free inductive Lie closure predicate avoiding `LieSubalgebra.lieSpan` (`sInf`). -/
inductive InductiveLieClosure {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (S : Set L) : L → Prop where
  | mem {x : L} : x ∈ S → InductiveLieClosure S x
  | zero : InductiveLieClosure S 0
  | add {x y : L} : InductiveLieClosure S x → InductiveLieClosure S y →
      InductiveLieClosure S (x + y)
  | smul (c : R) {x : L} : InductiveLieClosure S x → InductiveLieClosure S (c • x)
  | lie {x y : L} : InductiveLieClosure S x → InductiveLieClosure S y →
      InductiveLieClosure S ⁅x, y⁆

/-- Constructive Lie subalgebra generated by `S : Set L` (`0 Classical.choice`). -/
def constructiveLieClosure (R : Type*) {L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (S : Set L) : LieSubalgebra R L where
  carrier := { x | InductiveLieClosure (R := R) S x }
  zero_mem' := InductiveLieClosure.zero
  add_mem' hx hy := InductiveLieClosure.add hx hy
  smul_mem' c _ hx := InductiveLieClosure.smul c hx
  lie_mem' hx hy := InductiveLieClosure.lie hx hy

theorem mem_constructiveLieClosure_of_mem {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {S : Set L} {x : L} (hx : x ∈ S) : x ∈ constructiveLieClosure R S :=
  InductiveLieClosure.mem hx

/-- Choice-free subset inclusion replacing `LieSubalgebra.lieSpan_le` (`≤` pulls choice). -/
theorem constructiveLieClosure_subset {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    {S : Set L} {K : LieSubalgebra R L} (hS : ∀ x ∈ S, x ∈ K) :
    (constructiveLieClosure R S : Set L) ⊆ (K : Set L) := by
  intro x hx
  induction hx with
  | mem hx' => exact hS _ hx'
  | zero => exact K.zero_mem
  | add _ _ ihx ihy => exact K.add_mem ihx ihy
  | smul c _ ihx => exact K.smul_mem c ihx
  | lie _ _ ihx ihy => exact K.lie_mem ihx ihy

/-- Any family `𝒟` of noncommutative operatorial Killing fields has its constructive Lie closure
contained inside `ncOperatorialKillingLieSubalgebra ω g`. -/
theorem nc_constructiveLieClosure_subset_operatorialKilling
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (𝒟 : Set (InfoGeometry.Algebra.NonAssocDerivation.derivations R A))
    (h𝒟 : ∀ δ ∈ 𝒟, IsNCOperatorialKillingField ω g δ) :
    (constructiveLieClosure R 𝒟 :
        Set (InfoGeometry.Algebra.NonAssocDerivation.derivations R A)) ⊆
      (ncOperatorialKillingLieSubalgebra ω g :
        Set (InfoGeometry.Algebra.NonAssocDerivation.derivations R A)) :=
  constructiveLieClosure_subset h𝒟

/-- Pointwise form of `nc_constructiveLieClosure_subset_operatorialKilling`. -/
theorem nc_lieClosure_subset_operatorialKilling
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (𝒟 : Set (InfoGeometry.Algebra.NonAssocDerivation.derivations R A))
    (h𝒟 : ∀ δ ∈ 𝒟, IsNCOperatorialKillingField ω g δ)
    {δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A}
    (hδ : δ ∈ constructiveLieClosure R 𝒟) :
    δ ∈ ncOperatorialKillingLieSubalgebra ω g :=
  nc_constructiveLieClosure_subset_operatorialKilling ω g 𝒟 h𝒟 hδ

end NoncommutativeInfinitesimal

section CommutativeBridge

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

/-- Commutative `Derivation R A A` Killing predicate from the user blueprint. -/
def IsOperatorialKillingField
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (δ : Derivation R A A) : Prop :=
  (∀ a : A, ω (δ a) = 0) ∧ (∀ x y : A, g (δ x) y + g x (δ y) = 0)

/-- Choice-free `R`-linear embedding of commutative `Derivation R A A` into
`InfoGeometry.Algebra.NonAssocDerivation.derivations R A` (avoiding `Derivation.instLieRing`,
which pulls `Classical.choice` in Mathlib). -/
def commDerivationToNonAssoc :
    Derivation R A A →ₗ[R] InfoGeometry.Algebra.NonAssocDerivation.derivations R A where
  toFun δ :=
    ⟨δ.toLinearMap, fun x y => by
      change δ (x * y) = δ x * y + x * δ y
      rw [δ.leibniz x y, smul_eq_mul, smul_eq_mul, mul_comm y (δ x), add_comm]⟩
  map_add' {_ _} := by
    apply Subtype.ext
    ext a
    rfl
  map_smul' {_ _} := by
    apply Subtype.ext
    ext a
    rfl

@[simp]
theorem commDerivationToNonAssoc_apply (δ : Derivation R A A) (a : A) :
    ((commDerivationToNonAssoc δ :
      InfoGeometry.Algebra.NonAssocDerivation.derivations R A) : Module.End R A) a = δ a :=
  rfl

theorem commDerivationToNonAssoc_lie (δ₁ δ₂ : Derivation R A A) :
    commDerivationToNonAssoc ⁅δ₁, δ₂⁆ =
      ⁅commDerivationToNonAssoc δ₁, commDerivationToNonAssoc δ₂⁆ := by
  apply Subtype.ext
  ext a
  rfl

theorem isOperatorialKillingField_iff_nc
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (δ : Derivation R A A) :
    IsOperatorialKillingField ω g δ ↔
      IsNCOperatorialKillingField ω g (commDerivationToNonAssoc δ) :=
  Iff.rfl

theorem isOperatorialKillingField_zero
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    IsOperatorialKillingField ω g (0 : Derivation R A A) := by
  rw [isOperatorialKillingField_iff_nc, map_zero]
  exact (ncOperatorialKillingLieSubalgebra ω g).zero_mem

theorem isOperatorialKillingField_add
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    {δ₁ δ₂ : Derivation R A A}
    (h₁ : IsOperatorialKillingField ω g δ₁)
    (h₂ : IsOperatorialKillingField ω g δ₂) :
    IsOperatorialKillingField ω g (δ₁ + δ₂) := by
  rw [isOperatorialKillingField_iff_nc, map_add]
  exact (ncOperatorialKillingLieSubalgebra ω g).add_mem h₁ h₂

theorem isOperatorialKillingField_smul
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (c : R)
    {δ : Derivation R A A} (hδ : IsOperatorialKillingField ω g δ) :
    IsOperatorialKillingField ω g (c • δ) := by
  rw [isOperatorialKillingField_iff_nc, map_smul]
  exact (ncOperatorialKillingLieSubalgebra ω g).smul_mem c hδ

theorem isOperatorialKillingField_lie
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    {δ₁ δ₂ : Derivation R A A}
    (h₁ : IsOperatorialKillingField ω g δ₁)
    (h₂ : IsOperatorialKillingField ω g δ₂) :
    IsOperatorialKillingField ω g ⁅δ₁, δ₂⁆ := by
  rw [isOperatorialKillingField_iff_nc, commDerivationToNonAssoc_lie]
  exact (ncOperatorialKillingLieSubalgebra ω g).lie_mem h₁ h₂

end CommutativeBridge

-- ============================================================================
-- Section 2: Inner Modular Derivations ad_K & Owner Bridges
-- ============================================================================

section InnerDerivations

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra

variable (R : Type*) {A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Inner commutator endomorphism `x ↦ K * x - x * K` in `Module.End R A`. -/
def innerEnd (K : A) : Module.End R A where
  toFun := InfoGeometry.Modular.DualExponential.adK K
  map_add' := InfoGeometry.Modular.DualExponential.adK_map_add K
  map_smul' r x := by
    change K * (r • x) - (r • x) * K = r • (K * x - x * K)
    rw [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_sub]

@[simp]
theorem innerEnd_apply (K x : A) : innerEnd R K x = K * x - x * K := rfl

theorem innerEnd_isLeibniz (K : A) :
    InfoGeometry.Algebra.NonAssocDerivation.IsLeibniz R A (innerEnd R K) :=
  InfoGeometry.Modular.DualExponential.adK_leibniz K

/-- Bundled inner modular derivation `ad_K` in `NonAssocDerivation.derivations R A`. -/
def innerDerivationEnd (K : A) :
    InfoGeometry.Algebra.NonAssocDerivation.derivations R A :=
  ⟨innerEnd R K, innerEnd_isLeibniz R K⟩

@[simp]
theorem innerDerivationEnd_apply (K x : A) :
    ((innerDerivationEnd R K :
      InfoGeometry.Algebra.NonAssocDerivation.derivations R A) : Module.End R A) x =
      K * x - x * K :=
  rfl

variable {R}

theorem lie_innerDerivationEnd (K₁ K₂ : A) :
    ⁅innerDerivationEnd R K₁, innerDerivationEnd R K₂⁆ =
      innerDerivationEnd R (K₁ * K₂ - K₂ * K₁) := by
  apply Subtype.ext
  ext x
  change (K₁ * (K₂ * x - x * K₂) - (K₂ * x - x * K₂) * K₁) -
      (K₂ * (K₁ * x - x * K₁) - (K₁ * x - x * K₁) * K₂) =
      (K₁ * K₂ - K₂ * K₁) * x - x * (K₁ * K₂ - K₂ * K₁)
  simp only [mul_sub, sub_mul, mul_assoc]
  abel

theorem lie_derivation_innerDerivationEnd
    (D : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) (K : A) :
    ⁅D, innerDerivationEnd R K⁆ = innerDerivationEnd R ((D : Module.End R A) K) := by
  apply Subtype.ext
  ext x
  change (D : Module.End R A) (K * x - x * K) -
      (K * (D : Module.End R A) x - (D : Module.End R A) x * K) =
      (D : Module.End R A) K * x - x * (D : Module.End R A) K
  rw [lin_map_sub_cf, D.property K x, D.property x K]
  abel

/-- Forget `R`-linearity to obtain a `DualExponential.RingDerivation A`. -/
def toRingDerivation
    (D : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) :
    InfoGeometry.Modular.DualExponential.RingDerivation A where
  toFun := (D : Module.End R A)
  map_add' := (D : Module.End R A).map_add
  leibniz' := D.property

@[simp]
theorem toRingDerivation_apply
    (D : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) (x : A) :
    toRingDerivation D x = (D : Module.End R A) x :=
  rfl

theorem toRingDerivation_innerDerivationEnd (K : A) :
    toRingDerivation (innerDerivationEnd R K) =
      InfoGeometry.Modular.DualExponential.RingDerivation.innerDerivation K :=
  rfl

/-- Forget `R`-linearity to obtain a `NoncommutativeRN.NoncommutativeDerivation A`. -/
def toNoncommutativeDerivation
    (D : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) :
    InfoGeometry.Modular.NoncommutativeRN.NoncommutativeDerivation A where
  toFun := (D : Module.End R A)
  map_add' := (D : Module.End R A).map_add
  leibniz' := D.property

@[simp]
theorem toNoncommutativeDerivation_apply
    (D : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) (x : A) :
    toNoncommutativeDerivation D x = (D : Module.End R A) x :=
  rfl

theorem toNoncommutativeDerivation_innerDerivationEnd (K : A) :
    toNoncommutativeDerivation (innerDerivationEnd R K) =
      InfoGeometry.Modular.NoncommutativeRN.innerDerivationOf K :=
  rfl

theorem innerDerivationEnd_mem_ncOperatorialKilling_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (K : A) :
    innerDerivationEnd R K ∈ ncOperatorialKillingLieSubalgebra ω g ↔
      (∀ a : A, ω (K * a - a * K) = 0) ∧
        (∀ x y : A, g (K * x - x * K) y + g x (K * y - y * K) = 0) :=
  Iff.rfl

/-- Bilinear pairing `g_ω(x, y) = ω (x * y)` induced by a linear functional `ω`. -/
def trMetricOfState (ω : A →ₗ[R] R) : A →ₗ[R] A →ₗ[R] R where
  toFun x :=
    { toFun := fun y => ω (x * y)
      map_add' := fun y₁ y₂ => by rw [mul_add, ω.map_add]
      map_smul' := fun r y => by
        change ω (x * (r • y)) = r • ω (x * y)
        rw [Algebra.mul_smul_comm, ω.map_smul] }
  map_add' x₁ x₂ := by
    ext y
    change ω ((x₁ + x₂) * y) = ω (x₁ * y) + ω (x₂ * y)
    rw [add_mul, ω.map_add]
  map_smul' r x := by
    ext y
    change ω ((r • x) * y) = r * ω (x * y)
    rw [Algebra.smul_mul_assoc, ω.map_smul, smul_eq_mul]

@[simp]
theorem trMetricOfState_apply (ω : A →ₗ[R] R) (x y : A) :
    trMetricOfState ω x y = ω (x * y) :=
  rfl

/-- Every inner modular derivation `ad_K` is an operatorial Killing field for any cyclic state
`ω` and its induced trace pairing `trMetricOfState ω`. -/
theorem innerDerivationEnd_mem_ncOperatorialKilling_of_cyclic
    (ω : A →ₗ[R] R) (hcyc : ∀ x y : A, ω (x * y) = ω (y * x)) (K : A) :
    innerDerivationEnd R K ∈ ncOperatorialKillingLieSubalgebra ω (trMetricOfState ω) := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω (K * a - a * K) = 0
    rw [lin_map_sub_cf, hcyc K a, sub_self]
  · change ω ((K * x - x * K) * y) + ω (x * (K * y - y * K)) = 0
    rw [← ω.map_add]
    have hid : (K * x - x * K) * y + x * (K * y - y * K) = K * (x * y) - (x * y) * K := by
      simp only [sub_mul, mul_sub, mul_assoc]
      abel
    rw [hid, lin_map_sub_cf, hcyc K (x * y), sub_self]

end InnerDerivations

-- ============================================================================
-- Section 3: Group / Flow Layer (Choice-Free Closure for Arbitrary Group T)
-- ============================================================================

section AutomorphismFlows

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Left action of algebra automorphisms `A ≃ₐ[R] A` on functionals `A →ₗ[R] R` by pullback. -/
@[instance_reducible]
def autStateAction : MulAction (A ≃ₐ[R] A) (A →ₗ[R] R) where
  smul α ω := ω.comp α.symm.toLinearMap
  one_smul ω := by ext a; rfl
  mul_smul α β ω := by ext a; rfl

/-- Left action of algebra automorphisms `A ≃ₐ[R] A` on bilinear metrics `A →ₗ[R] A →ₗ[R] R`
by pullback. -/
@[instance_reducible]
def autMetricAction : MulAction (A ≃ₐ[R] A) (A →ₗ[R] A →ₗ[R] R) where
  smul α g :=
    LinearMap.mk₂ R (fun x y => g (α.symm x) (α.symm y))
      (fun x₁ x₂ y => by rw [map_add, g.map_add, LinearMap.add_apply])
      (fun c x y => by rw [map_smul, g.map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun x y₁ y₂ => by rw [map_add, (g (α.symm x)).map_add])
      (fun c x y => by rw [map_smul, (g (α.symm x)).map_smul, smul_eq_mul])
  one_smul g := by ext x y; rfl
  mul_smul α β g := by ext x y; rfl

attribute [local instance] autStateAction autMetricAction

/-- The Erlangen stabilizer of `(ω, g)` inside `Aut(A) = (A ≃ₐ[R] A)`. -/
def stateMetricAutomorphismSubgroup
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) : Subgroup (A ≃ₐ[R] A) :=
  MulAction.stabilizer (A ≃ₐ[R] A) ω ⊓ MulAction.stabilizer (A ≃ₐ[R] A) g

@[simp]
theorem mem_stateMetricAutomorphismSubgroup_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (α : A ≃ₐ[R] A) :
    α ∈ stateMetricAutomorphismSubgroup ω g ↔
      (∀ a : A, ω (α a) = ω a) ∧ (∀ x y : A, g (α x) (α y) = g x y) := by
  constructor
  · rintro ⟨hω, hg⟩
    refine ⟨fun a => ?_, fun x y => ?_⟩
    · have ha := congrArg (fun φ : A →ₗ[R] R => φ (α a)) hω
      change ω (α.symm (α a)) = ω (α a) at ha
      rw [α.symm_apply_apply] at ha
      exact ha.symm
    · have hxy := congrArg (fun B : A →ₗ[R] A →ₗ[R] R => B (α x) (α y)) hg
      change g (α.symm (α x)) (α.symm (α y)) = g (α x) (α y) at hxy
      rw [α.symm_apply_apply, α.symm_apply_apply] at hxy
      exact hxy.symm
  · rintro ⟨hω, hg⟩
    refine ⟨?_, ?_⟩
    · ext a
      change ω (α.symm a) = ω a
      rw [← hω (α.symm a), α.apply_symm_apply]
    · ext x y
      change g (α.symm x) (α.symm y) = g x y
      rw [← hg (α.symm x) (α.symm y), α.apply_symm_apply, α.apply_symm_apply]

/-- Choice-free inductive subgroup closure avoiding `Subgroup.closure` (`sInf`). -/
inductive InductiveSubgroupClosure {G : Type*} [Group G] (S : Set G) : G → Prop where
  | mem {x : G} : x ∈ S → InductiveSubgroupClosure S x
  | one : InductiveSubgroupClosure S 1
  | mul {x y : G} : InductiveSubgroupClosure S x → InductiveSubgroupClosure S y →
      InductiveSubgroupClosure S (x * y)
  | inv {x : G} : InductiveSubgroupClosure S x → InductiveSubgroupClosure S x⁻¹

/-- Constructive subgroup generated by `S : Set G` (`0 Classical.choice`). -/
def constructiveSubgroupClosure {G : Type*} [Group G] (S : Set G) : Subgroup G where
  carrier := { x | InductiveSubgroupClosure S x }
  one_mem' := InductiveSubgroupClosure.one
  mul_mem' hx hy := InductiveSubgroupClosure.mul hx hy
  inv_mem' hx := InductiveSubgroupClosure.inv hx

theorem mem_constructiveSubgroupClosure_of_mem {G : Type*} [Group G] {S : Set G} {x : G}
    (hx : x ∈ S) : x ∈ constructiveSubgroupClosure S :=
  InductiveSubgroupClosure.mem hx

theorem constructiveSubgroupClosure_le {G : Type*} [Group G] {S : Set G} {H : Subgroup G}
    (hS : ∀ x ∈ S, x ∈ H) :
    constructiveSubgroupClosure S ≤ H := by
  intro x hx
  induction hx with
  | mem hx' => exact hS _ hx'
  | one => exact H.one_mem
  | mul _ _ ihx ihy => exact H.mul_mem ihx ihy
  | inv _ ihx => exact H.inv_mem ihx

/-- Any family `ℱ` of `T`-parameterized automorphism flows (`[Group T]`) preserving `(ω, g)`
has its constructive generated subgroup contained in `stateMetricAutomorphismSubgroup ω g`. -/
theorem aut_erlangen_closure_of_killing_flows
    {T : Type*} [Group T]
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (ℱ : Set (T →* (A ≃ₐ[R] A)))
    (hℱ : ∀ α ∈ ℱ, ∀ t : T, α t ∈ stateMetricAutomorphismSubgroup ω g) :
    constructiveSubgroupClosure (⋃ α ∈ ℱ, Set.range α) ≤
      stateMetricAutomorphismSubgroup ω g := by
  refine constructiveSubgroupClosure_le ?_
  rintro φ ⟨_, ⟨α, rfl⟩, ⟨_, ⟨hα, rfl⟩, t, rfl⟩⟩
  exact hℱ α hα t

/-- Specialization of `aut_erlangen_closure_of_killing_flows` to an arbitrary additive group
`[AddCommGroup T]` via `Multiplicative T →* (A ≃ₐ[R] A)`. -/
theorem aut_erlangen_closure_of_add_flows
    {T : Type*} [AddCommGroup T]
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (ℱ : Set (Multiplicative T →* (A ≃ₐ[R] A)))
    (hℱ : ∀ α ∈ ℱ, ∀ t : T, α (Multiplicative.ofAdd t) ∈ stateMetricAutomorphismSubgroup ω g) :
    constructiveSubgroupClosure (⋃ α ∈ ℱ, Set.range α) ≤
      stateMetricAutomorphismSubgroup ω g := by
  refine aut_erlangen_closure_of_killing_flows ω g ℱ ?_
  intro α hα t
  exact hℱ α hα (Multiplicative.toAdd t)

end AutomorphismFlows

-- ============================================================================
-- Section 4: Galois Connection, SemidirectGroup, conjDerivation & Erlangen20Datum
-- ============================================================================

section ErlangenBridges

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 100] LieAlgebra.ofAssociativeAlgebra
attribute [local instance] autStateAction autMetricAction

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Explicit `MulSemiringAction` of `A ≃ₐ[R] A` on `A` (choice-free). -/
@[instance_reducible]
def autMulSemiringAction : MulSemiringAction (A ≃ₐ[R] A) A where
  smul α a := α a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero α := α.map_zero
  smul_add α := α.map_add
  smul_one α := α.map_one
  smul_mul α := α.map_mul

/-- Conjunction characterization avoiding `le_inf_iff` (`Classical.choice`). -/
theorem stateMetric_and_fixingSubgroup_iff
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    (H : Subgroup (A ≃ₐ[R] A)) (S : Set A) :
    (H ≤ stateMetricAutomorphismSubgroup ω g ∧
      H ≤ InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
        (G := A ≃ₐ[R] A) (A := A) S) ↔
      (H ≤ stateMetricAutomorphismSubgroup ω g ∧
        S ⊆ InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixedPointSet
          (G := A ≃ₐ[R] A) (A := A) H) := by
  rw [InfoGeometry.Canonical.OperatorErlangenFixedPoints.subgroup_le_fixingSubgroup_iff]

/-- Galois-connection closure for flows preserving `(ω, g)` and fixing an observable set `S`. -/
theorem aut_erlangen_closure_le_fixingSubgroup
    {T : Type*} [Group T]
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) (S : Set A)
    (ℱ : Set (T →* (A ≃ₐ[R] A)))
    (hℱ : ∀ α ∈ ℱ, ∀ t : T, α t ∈ stateMetricAutomorphismSubgroup ω g)
    (hFix : ∀ α ∈ ℱ, ∀ t : T, ∀ a ∈ S, (α t) a = a) :
    constructiveSubgroupClosure (⋃ α ∈ ℱ, Set.range α) ≤ stateMetricAutomorphismSubgroup ω g ∧
      constructiveSubgroupClosure (⋃ α ∈ ℱ, Set.range α) ≤
        InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
          (G := A ≃ₐ[R] A) (A := A) S := by
  refine ⟨aut_erlangen_closure_of_killing_flows ω g ℱ hℱ, ?_⟩
  refine constructiveSubgroupClosure_le ?_
  rintro φ ⟨_, ⟨α, rfl⟩, ⟨_, ⟨hα, rfl⟩, t, rfl⟩⟩ a ha
  exact hFix α hα t a ha

variable (R) in
/-- Inner conjugation automorphism `x ↦ u * x * u⁻¹` induced by a unit `u : Aˣ`. -/
def conjAlgEquivOfUnit (u : Aˣ) : A ≃ₐ[R] A where
  toFun x := (u : A) * x * ((u⁻¹ : Aˣ) : A)
  invFun x := ((u⁻¹ : Aˣ) : A) * x * (u : A)
  left_inv x := by
    calc
      ((u⁻¹ : Aˣ) : A) * ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * (u : A) =
          (((u⁻¹ : Aˣ) : A) * (u : A)) * x * (((u⁻¹ : Aˣ) : A) * (u : A)) := by
            simp only [mul_assoc]
      _ = 1 * x * 1 := by rw [Units.inv_mul]
      _ = x := by rw [one_mul, mul_one]
  right_inv x := by
    calc
      (u : A) * (((u⁻¹ : Aˣ) : A) * x * (u : A)) * ((u⁻¹ : Aˣ) : A) =
          ((u : A) * ((u⁻¹ : Aˣ) : A)) * x * ((u : A) * ((u⁻¹ : Aˣ) : A)) := by
            simp only [mul_assoc]
      _ = 1 * x * 1 := by rw [Units.mul_inv]
      _ = x := by rw [one_mul, mul_one]
  map_mul' x y := by
    calc
      (u : A) * (x * y) * ((u⁻¹ : Aˣ) : A) =
          ((u : A) * x * 1) * (y * ((u⁻¹ : Aˣ) : A)) := by
            simp only [mul_one, mul_assoc]
      _ = ((u : A) * x * (((u⁻¹ : Aˣ) : A) * (u : A))) * (y * ((u⁻¹ : Aˣ) : A)) := by
            rw [Units.inv_mul]
      _ = ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * ((u : A) * y * ((u⁻¹ : Aˣ) : A)) := by
            simp only [mul_assoc]
  map_add' x y := by
    simp only [mul_add, add_mul]
  commutes' r := by
    rw [← Algebra.commutes r (u : A), mul_assoc, Units.mul_inv, mul_one]

@[simp]
theorem conjAlgEquivOfUnit_apply (u : Aˣ) (x : A) :
    conjAlgEquivOfUnit R u x = (u : A) * x * ((u⁻¹ : Aˣ) : A) :=
  rfl

variable (R A) in
/-- Group homomorphism embedding `Aˣ` into `A ≃ₐ[R] A` via inner conjugation. -/
def innerConjHom : Aˣ →* (A ≃ₐ[R] A) where
  toFun := conjAlgEquivOfUnit R
  map_one' := by
    ext x
    change (1 : A) * x * (1 : A) = x
    rw [one_mul, mul_one]
  map_mul' u v := by
    ext x
    change ((u * v : Aˣ) : A) * x * (((u * v : Aˣ)⁻¹ : Aˣ) : A) =
      (u : A) * ((v : A) * x * ((v⁻¹ : Aˣ) : A)) * ((u⁻¹ : Aˣ) : A)
    rw [Units.val_mul, mul_inv_rev, Units.val_mul]
    simp only [mul_assoc]

theorem conjAlgEquivOfUnit_mem_fixingSubgroup_iff (u : Aˣ) (S : Set A) :
    conjAlgEquivOfUnit R u ∈
        InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
          (G := A ≃ₐ[R] A) (A := A) S ↔
      ∀ a ∈ S, (u : A) * a = a * (u : A) := by
  rw [InfoGeometry.Canonical.OperatorErlangenFixedPoints.mem_fixingSubgroup_iff]
  constructor
  · intro h a ha
    have hconj : (u : A) * a * ((u⁻¹ : Aˣ) : A) = a := h a ha
    calc
      (u : A) * a = (u : A) * a * 1 := (mul_one _).symm
      _ = (u : A) * a * (((u⁻¹ : Aˣ) : A) * (u : A)) := by rw [Units.inv_mul]
      _ = ((u : A) * a * ((u⁻¹ : Aˣ) : A)) * (u : A) := by simp only [mul_assoc]
      _ = a * (u : A) := by rw [hconj]
  · intro h a ha
    change (u : A) * a * ((u⁻¹ : Aˣ) : A) = a
    rw [h a ha, mul_assoc, Units.mul_inv, mul_one]

/-- Every inner unit conjugation preserves any cyclic functional `ω` and its induced trace pairing
`trMetricOfState ω`. -/
theorem conjAlgEquivOfUnit_mem_stateMetric_of_cyclic
    (ω : A →ₗ[R] R) (hcyc : ∀ x y : A, ω (x * y) = ω (y * x)) (u : Aˣ) :
    conjAlgEquivOfUnit R u ∈ stateMetricAutomorphismSubgroup ω (trMetricOfState ω) := by
  rw [mem_stateMetricAutomorphismSubgroup_iff]
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω ((u : A) * a * ((u⁻¹ : Aˣ) : A)) = ω a
    rw [hcyc ((u : A) * a) ((u⁻¹ : Aˣ) : A), ← mul_assoc, Units.inv_mul, one_mul]
  · change ω (((u : A) * x * ((u⁻¹ : Aˣ) : A)) * ((u : A) * y * ((u⁻¹ : Aˣ) : A))) = ω (x * y)
    have hmul :
        ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * ((u : A) * y * ((u⁻¹ : Aˣ) : A)) =
          (u : A) * (x * y) * ((u⁻¹ : Aˣ) : A) := by
      calc
        ((u : A) * x * ((u⁻¹ : Aˣ) : A)) * ((u : A) * y * ((u⁻¹ : Aˣ) : A)) =
            (u : A) * x * (((u⁻¹ : Aˣ) : A) * (u : A)) * y * ((u⁻¹ : Aˣ) : A) := by
              simp only [mul_assoc]
        _ = (u : A) * x * 1 * y * ((u⁻¹ : Aˣ) : A) := by rw [Units.inv_mul]
        _ = (u : A) * (x * y) * ((u⁻¹ : Aˣ) : A) := by simp only [mul_one, mul_assoc]
    rw [hmul, hcyc ((u : A) * (x * y)) ((u⁻¹ : Aˣ) : A), ← mul_assoc, Units.inv_mul, one_mul]

/-- Bridge between `InfoGeometry.Modular.Group.SemidirectGroup A` and `A ≃ₐ[R] A` composition when
the outer ring automorphism is `R`-linear. -/
theorem semidirectAction_eq_conjAlgEquiv_comp
    (G : InfoGeometry.Modular.Group.SemidirectGroup A)
    (hlin : ∀ r : R, G.aut (algebraMap R A r) = algebraMap R A r) (x : A) :
    let α : A ≃ₐ[R] A :=
      { G.aut with
        commutes' := hlin }
    InfoGeometry.Modular.Group.action G x =
      (conjAlgEquivOfUnit R G.unit * α) x :=
  rfl

/-- Klein conjugation of a noncommutative derivation by an algebra automorphism `α : A ≃ₐ[R] A`. -/
def conjDerivation (α : A ≃ₐ[R] A)
    (δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) :
    InfoGeometry.Algebra.NonAssocDerivation.derivations R A :=
  ⟨α.toLinearMap.comp ((δ : Module.End R A).comp α.symm.toLinearMap), fun x y => by
    change α ((δ : Module.End R A) (α.symm (x * y))) =
      α ((δ : Module.End R A) (α.symm x)) * y + x * α ((δ : Module.End R A) (α.symm y))
    rw [map_mul α.symm, δ.property (α.symm x) (α.symm y), map_add α, map_mul α, map_mul α,
      α.apply_symm_apply, α.apply_symm_apply]⟩

@[simp]
theorem conjDerivation_apply (α : A ≃ₐ[R] A)
    (δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) (x : A) :
    ((conjDerivation α δ :
      InfoGeometry.Algebra.NonAssocDerivation.derivations R A) : Module.End R A) x =
      α ((δ : Module.End R A) (α.symm x)) :=
  rfl

/-- Klein conjugation by an `(ω, g)`-preserving automorphism preserves the Killing Lie
subalgebra `ncOperatorialKillingLieSubalgebra ω g`. -/
theorem conjDerivation_mem_ncOperatorialKilling
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R)
    {α : A ≃ₐ[R] A} (hα : α ∈ stateMetricAutomorphismSubgroup ω g)
    {δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A}
    (hδ : δ ∈ ncOperatorialKillingLieSubalgebra ω g) :
    conjDerivation α δ ∈ ncOperatorialKillingLieSubalgebra ω g := by
  rw [mem_stateMetricAutomorphismSubgroup_iff] at hα
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · change ω (α ((δ : Module.End R A) (α.symm a))) = 0
    rw [hα.1 ((δ : Module.End R A) (α.symm a)), hδ.1 (α.symm a)]
  · change g (α ((δ : Module.End R A) (α.symm x))) y +
        g x (α ((δ : Module.End R A) (α.symm y))) = 0
    calc
      g (α ((δ : Module.End R A) (α.symm x))) y +
          g x (α ((δ : Module.End R A) (α.symm y))) =
          g (α ((δ : Module.End R A) (α.symm x))) (α (α.symm y)) +
            g (α (α.symm x)) (α ((δ : Module.End R A) (α.symm y))) := by
              rw [α.apply_symm_apply, α.apply_symm_apply]
      _ = g ((δ : Module.End R A) (α.symm x)) (α.symm y) +
            g (α.symm x) ((δ : Module.End R A) (α.symm y)) := by
              rw [hα.2, hα.2]
      _ = 0 := hδ.2 (α.symm x) (α.symm y)

theorem conjDerivation_innerDerivationEnd (α : A ≃ₐ[R] A) (K : A) :
    conjDerivation α (innerDerivationEnd R K) = innerDerivationEnd R (α K) := by
  apply Subtype.ext
  ext x
  change α.toLinearMap (K * α.symm x - α.symm x * K) = α K * x - x * α K
  rw [lin_map_sub_cf α.toLinearMap]
  change α (K * α.symm x) - α (α.symm x * K) = α K * x - x * α K
  rw [map_mul α, map_mul α, α.apply_symm_apply]

theorem conjDerivation_innerDerivationEnd_eq_of_mem_fixingSubgroup
    {α : A ≃ₐ[R] A} (K : A)
    (hα : α ∈ InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
      (G := A ≃ₐ[R] A) (A := A) {K}) :
    conjDerivation α (innerDerivationEnd R K) = innerDerivationEnd R K := by
  rw [conjDerivation_innerDerivationEnd]
  have hK : α K = K := hα K (Set.mem_singleton K)
  rw [hK]

/-- Choice-free full endomorphism subalgebra replacing `⊤ : Subalgebra R (Module.End R A)`. -/
def fullEndSubalgebra (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] :
    Subalgebra R (Module.End R A) where
  carrier := Set.univ
  mul_mem' _ _ := trivial
  one_mem' := trivial
  add_mem' _ _ := trivial
  zero_mem' := trivial
  algebraMap_mem' _ := trivial

/-- Choice-free `Erlangen20Datum` packaging the Killing Lie algebra representation,
`stateMetricAutomorphismSubgroup ω g`, and `(ω, g)` invariants. -/
def erlangen20KillingDatum
    (ω : A →ₗ[R] R) (g : A →ₗ[R] A →ₗ[R] R) :
    InfoGeometry.Canonical.Erlangen20OperatorGeometryDatum.Erlangen20Datum
      R A (ncOperatorialKillingLieSubalgebra ω g)
      (Subgroup (A ≃ₐ[R] A))
      ((A →ₗ[R] R) × (A →ₗ[R] A →ₗ[R] R)) where
  operatorAlgebra := fullEndSubalgebra R A
  representation :=
    { toFun := fun δ => ((δ : InfoGeometry.Algebra.NonAssocDerivation.derivations R A) :
        Module.End R A)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      map_lie' := fun {_ _} => rfl }
  representation_mem := fun _ => trivial
  symmetryData := stateMetricAutomorphismSubgroup ω g
  invariantData := (ω, g)

end ErlangenBridges

-- ============================================================================
-- Section 5: Choice-Free Noncommuting 2×2 Matrix Witness (Mat2 ℤ)
-- ============================================================================

section MatrixWitness

/-- Constructive `2×2` matrix ring over `R`, avoiding Mathlib `Matrix.mul` / `ℚ` choice pulls. -/
@[ext]
structure Mat2 (R : Type*) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R
  deriving Inhabited

namespace Mat2

section Instances

variable {R : Type*} [CommRing R]

@[instance_reducible]
def zero : Mat2 R := ⟨0, 0, 0, 0⟩

@[instance_reducible]
def one : Mat2 R := ⟨1, 0, 0, 1⟩

@[instance_reducible]
def add (X Y : Mat2 R) : Mat2 R :=
  ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩

@[instance_reducible]
def neg (X : Mat2 R) : Mat2 R :=
  ⟨-X.a00, -X.a01, -X.a10, -X.a11⟩

@[instance_reducible]
def sub (X Y : Mat2 R) : Mat2 R :=
  ⟨X.a00 - Y.a00, X.a01 - Y.a01, X.a10 - Y.a10, X.a11 - Y.a11⟩

@[instance_reducible]
def mul (X Y : Mat2 R) : Mat2 R :=
  ⟨X.a00 * Y.a00 + X.a01 * Y.a10,
   X.a00 * Y.a01 + X.a01 * Y.a11,
   X.a10 * Y.a00 + X.a11 * Y.a10,
   X.a10 * Y.a01 + X.a11 * Y.a11⟩

@[instance_reducible]
def nsmul (n : ℕ) (X : Mat2 R) : Mat2 R :=
  ⟨n • X.a00, n • X.a01, n • X.a10, n • X.a11⟩

@[instance_reducible]
def zsmul (z : ℤ) (X : Mat2 R) : Mat2 R :=
  ⟨z • X.a00, z • X.a01, z • X.a10, z • X.a11⟩

@[instance_reducible]
def smul (r : R) (X : Mat2 R) : Mat2 R :=
  ⟨r * X.a00, r * X.a01, r * X.a10, r * X.a11⟩

@[instance_reducible]
instance instZero : Zero (Mat2 R) := ⟨zero⟩
@[instance_reducible]
instance instOne : One (Mat2 R) := ⟨one⟩
@[instance_reducible]
instance instAdd : Add (Mat2 R) := ⟨add⟩
@[instance_reducible]
instance instNeg : Neg (Mat2 R) := ⟨neg⟩
@[instance_reducible]
instance instSub : Sub (Mat2 R) := ⟨sub⟩
@[instance_reducible]
instance instMul : Mul (Mat2 R) := ⟨mul⟩
@[instance_reducible]
instance instSMulNat : SMul ℕ (Mat2 R) := ⟨nsmul⟩
@[instance_reducible]
instance instSMulInt : SMul ℤ (Mat2 R) := ⟨zsmul⟩
@[instance_reducible]
instance instSMulR : SMul R (Mat2 R) := ⟨smul⟩

private theorem one_a00 : (1 : Mat2 R).a00 = 1 := rfl
private theorem one_a01 : (1 : Mat2 R).a01 = 0 := rfl
private theorem one_a10 : (1 : Mat2 R).a10 = 0 := rfl
private theorem one_a11 : (1 : Mat2 R).a11 = 1 := rfl

private theorem add_a00 (X Y : Mat2 R) : (X + Y).a00 = X.a00 + Y.a00 := rfl
private theorem add_a01 (X Y : Mat2 R) : (X + Y).a01 = X.a01 + Y.a01 := rfl
private theorem add_a10 (X Y : Mat2 R) : (X + Y).a10 = X.a10 + Y.a10 := rfl
private theorem add_a11 (X Y : Mat2 R) : (X + Y).a11 = X.a11 + Y.a11 := rfl

private theorem mul_a00 (X Y : Mat2 R) : (X * Y).a00 = X.a00 * Y.a00 + X.a01 * Y.a10 := rfl
private theorem mul_a01 (X Y : Mat2 R) : (X * Y).a01 = X.a00 * Y.a01 + X.a01 * Y.a11 := rfl
private theorem mul_a10 (X Y : Mat2 R) : (X * Y).a10 = X.a10 * Y.a00 + X.a11 * Y.a10 := rfl
private theorem mul_a11 (X Y : Mat2 R) : (X * Y).a11 = X.a10 * Y.a01 + X.a11 * Y.a11 := rfl

private theorem smul_a00 (r : R) (X : Mat2 R) : (r • X).a00 = r * X.a00 := rfl
private theorem smul_a01 (r : R) (X : Mat2 R) : (r • X).a01 = r * X.a01 := rfl
private theorem smul_a10 (r : R) (X : Mat2 R) : (r • X).a10 = r * X.a10 := rfl
private theorem smul_a11 (r : R) (X : Mat2 R) : (r • X).a11 = r * X.a11 := rfl

@[instance_reducible]
instance instRing : Ring (Mat2 R) where
  add := (· + ·)
  add_assoc X Y Z := by ext <;> exact _root_.add_assoc _ _ _
  zero := 0
  zero_add X := by ext <;> exact _root_.zero_add _
  add_zero X := by ext <;> exact _root_.add_zero _
  nsmul := nsmul
  nsmul_zero X := by ext <;> exact _root_.zero_nsmul _
  nsmul_succ n X := by ext <;> exact _root_.succ_nsmul _ _
  neg := Neg.neg
  zsmul := zsmul
  zsmul_zero' X := by ext <;> exact _root_.zero_zsmul _
  zsmul_succ' n X := by
    ext
    · change ((n + 1 : ℕ) : ℤ) • X.a00 = (n : ℤ) • X.a00 + X.a00
      rw [Nat.cast_succ, _root_.add_zsmul, _root_.one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • X.a01 = (n : ℤ) • X.a01 + X.a01
      rw [Nat.cast_succ, _root_.add_zsmul, _root_.one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • X.a10 = (n : ℤ) • X.a10 + X.a10
      rw [Nat.cast_succ, _root_.add_zsmul, _root_.one_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • X.a11 = (n : ℤ) • X.a11 + X.a11
      rw [Nat.cast_succ, _root_.add_zsmul, _root_.one_zsmul]
  zsmul_neg' n X := by
    ext
    · change (Int.negSucc n : ℤ) • X.a00 = -(((n + 1 : ℕ) : ℤ) • X.a00)
      rw [Int.negSucc_eq, _root_.neg_smul, Nat.cast_succ]
    · change (Int.negSucc n : ℤ) • X.a01 = -(((n + 1 : ℕ) : ℤ) • X.a01)
      rw [Int.negSucc_eq, _root_.neg_smul, Nat.cast_succ]
    · change (Int.negSucc n : ℤ) • X.a10 = -(((n + 1 : ℕ) : ℤ) • X.a10)
      rw [Int.negSucc_eq, _root_.neg_smul, Nat.cast_succ]
    · change (Int.negSucc n : ℤ) • X.a11 = -(((n + 1 : ℕ) : ℤ) • X.a11)
      rw [Int.negSucc_eq, _root_.neg_smul, Nat.cast_succ]
  sub := (· - ·)
  sub_eq_add_neg X Y := by ext <;> exact _root_.sub_eq_add_neg _ _
  neg_add_cancel X := by ext <;> exact _root_.neg_add_cancel _
  add_comm X Y := by ext <;> exact _root_.add_comm _ _
  mul := (· * ·)
  left_distrib X Y Z := by
    ext
    · rw [mul_a00, add_a00, add_a10, add_a00, mul_a00, mul_a00]; ring
    · rw [mul_a01, add_a01, add_a11, add_a01, mul_a01, mul_a01]; ring
    · rw [mul_a10, add_a00, add_a10, add_a10, mul_a10, mul_a10]; ring
    · rw [mul_a11, add_a01, add_a11, add_a11, mul_a11, mul_a11]; ring
  right_distrib X Y Z := by
    ext
    · rw [mul_a00, add_a00, add_a01, add_a00, mul_a00, mul_a00]; ring
    · rw [mul_a01, add_a00, add_a01, add_a01, mul_a01, mul_a01]; ring
    · rw [mul_a10, add_a10, add_a11, add_a10, mul_a10, mul_a10]; ring
    · rw [mul_a11, add_a10, add_a11, add_a11, mul_a11, mul_a11]; ring
  zero_mul X := by
    ext
    · change 0 * X.a00 + 0 * X.a10 = 0; ring
    · change 0 * X.a01 + 0 * X.a11 = 0; ring
    · change 0 * X.a00 + 0 * X.a10 = 0; ring
    · change 0 * X.a01 + 0 * X.a11 = 0; ring
  mul_zero X := by
    ext
    · change X.a00 * 0 + X.a01 * 0 = 0; ring
    · change X.a00 * 0 + X.a01 * 0 = 0; ring
    · change X.a10 * 0 + X.a11 * 0 = 0; ring
    · change X.a10 * 0 + X.a11 * 0 = 0; ring
  mul_assoc X Y Z := by
    ext
    · rw [mul_a00, mul_a00, mul_a01, mul_a00, mul_a00, mul_a10]; ring
    · rw [mul_a01, mul_a00, mul_a01, mul_a01, mul_a01, mul_a11]; ring
    · rw [mul_a10, mul_a10, mul_a11, mul_a10, mul_a00, mul_a10]; ring
    · rw [mul_a11, mul_a10, mul_a11, mul_a11, mul_a01, mul_a11]; ring
  one := 1
  one_mul X := by
    ext
    · rw [mul_a00, one_a00, one_a01]; ring
    · rw [mul_a01, one_a00, one_a01]; ring
    · rw [mul_a10, one_a10, one_a11]; ring
    · rw [mul_a11, one_a10, one_a11]; ring
  mul_one X := by
    ext
    · rw [mul_a00, one_a00, one_a10]; ring
    · rw [mul_a01, one_a01, one_a11]; ring
    · rw [mul_a10, one_a00, one_a10]; ring
    · rw [mul_a11, one_a01, one_a11]; ring
  natCast n := ⟨n, 0, 0, n⟩
  natCast_zero := by
    ext
    · exact _root_.Nat.cast_zero
    · rfl
    · rfl
    · exact _root_.Nat.cast_zero
  natCast_succ n := by
    ext
    · change ((n + 1 : ℕ) : R) = (n : R) + 1; exact Nat.cast_succ n
    · change (0 : R) = 0 + 0; exact (add_zero 0).symm
    · change (0 : R) = 0 + 0; exact (add_zero 0).symm
    · change ((n + 1 : ℕ) : R) = (n : R) + 1; exact Nat.cast_succ n
  intCast z := ⟨z, 0, 0, z⟩
  intCast_ofNat n := by
    ext
    · exact Int.cast_natCast n
    · rfl
    · rfl
    · exact Int.cast_natCast n
  intCast_negSucc n := by
    ext
    · change (Int.negSucc n : R) = -((n + 1 : ℕ) : R); exact Int.cast_negSucc n
    · change (0 : R) = -0; exact neg_zero.symm
    · change (0 : R) = -0; exact neg_zero.symm
    · change (Int.negSucc n : R) = -((n + 1 : ℕ) : R); exact Int.cast_negSucc n

@[instance_reducible]
instance instModule : Module R (Mat2 R) where
  smul := smul
  one_smul X := by ext <;> exact _root_.one_mul _
  mul_smul r s X := by ext <;> exact _root_.mul_assoc _ _ _
  smul_zero r := by ext <;> exact MulZeroClass.mul_zero _
  smul_add r X Y := by ext <;> exact _root_.mul_add _ _ _
  add_smul r s X := by ext <;> exact _root_.add_mul _ _ _
  zero_smul X := by ext <;> exact MulZeroClass.zero_mul _

@[instance_reducible]
instance instAlgebra : Algebra R (Mat2 R) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => by
        ext
        · rw [mul_a00]; ring
        · rw [mul_a01]; ring
        · rw [mul_a10]; ring
        · rw [mul_a11]; ring
      map_zero' := rfl
      map_add' := fun r s => by
        ext
        · rw [add_a00]
        · rw [add_a01, add_zero]
        · rw [add_a10, add_zero]
        · rw [add_a11] }
  commutes' r X := by
    ext
    · rw [mul_a00, mul_a00]; change r * X.a00 + 0 * X.a10 = X.a00 * r + X.a01 * 0; ring
    · rw [mul_a01, mul_a01]; change r * X.a01 + 0 * X.a11 = X.a00 * 0 + X.a01 * r; ring
    · rw [mul_a10, mul_a10]; change 0 * X.a00 + r * X.a10 = X.a10 * r + X.a11 * 0; ring
    · rw [mul_a11, mul_a11]; change 0 * X.a01 + r * X.a11 = X.a10 * 0 + X.a11 * r; ring
  smul_def' r X := by
    ext
    · rw [smul_a00, mul_a00]; change r * X.a00 = r * X.a00 + 0 * X.a10; ring
    · rw [smul_a01, mul_a01]; change r * X.a01 = r * X.a01 + 0 * X.a11; ring
    · rw [smul_a10, mul_a10]; change r * X.a10 = 0 * X.a00 + r * X.a10; ring
    · rw [smul_a11, mul_a11]; change r * X.a11 = 0 * X.a01 + r * X.a11; ring

/-- Trace functional on `Mat2 R`. -/
def tr : Mat2 R →ₗ[R] R where
  toFun X := X.a00 + X.a11
  map_add' X Y := by
    change (X.a00 + Y.a00) + (X.a11 + Y.a11) = (X.a00 + X.a11) + (Y.a00 + Y.a11)
    ring
  map_smul' r X := by
    change r * X.a00 + r * X.a11 = r * (X.a00 + X.a11)
    ring

@[simp]
theorem tr_apply (X : Mat2 R) : tr X = X.a00 + X.a11 := rfl

theorem tr_mul_comm
    (X Y : Mat2 R) : tr (X * Y) = tr (Y * X) := by
  change (X.a00 * Y.a00 + X.a01 * Y.a10) + (X.a10 * Y.a01 + X.a11 * Y.a11) =
    (Y.a00 * X.a00 + Y.a01 * X.a10) + (Y.a10 * X.a01 + Y.a11 * X.a11)
  ring

/-- Trace bilinear pairing `tr (X * Y)` on `Mat2 R`. -/
def trMetric : Mat2 R →ₗ[R] Mat2 R →ₗ[R] R :=
  trMetricOfState (tr (R := R))

@[simp]
theorem trMetric_apply (X Y : Mat2 R) : trMetric X Y = tr (X * Y) := rfl

end Instances

end Mat2

/-- Concrete upper-triangular nilpotent matrix unit `E₀₁` in `Mat2 ℤ`. -/
def mat2E01 : Mat2 ℤ := ⟨0, 1, 0, 0⟩

/-- Concrete lower-triangular nilpotent matrix unit `E₁₀` in `Mat2 ℤ`. -/
def mat2E10 : Mat2 ℤ := ⟨0, 0, 1, 0⟩

/-- Trap T16 noncommutativity witness: `E₀₁ * E₁₀ ≠ E₁₀ * E₀₁` (`0 Classical.choice`). -/
theorem mat2E01_mul_mat2E10_ne : mat2E01 * mat2E10 ≠ mat2E10 * mat2E01 := by
  intro h
  have h00 := congrArg Mat2.a00 h
  change (1 : ℤ) = 0 at h00
  exact absurd h00 (by decide)

/-- Traceless diagonal generator `K = diag(1, -1)` in `Mat2 ℤ`. -/
def mat2K : Mat2 ℤ := ⟨1, 0, 0, -1⟩

theorem mat2K_innerDerivationEnd_mem_killing :
    innerDerivationEnd ℤ mat2K ∈
      ncOperatorialKillingLieSubalgebra (Mat2.tr (R := ℤ)) (Mat2.trMetric (R := ℤ)) :=
  innerDerivationEnd_mem_ncOperatorialKilling_of_cyclic
    (Mat2.tr (R := ℤ)) Mat2.tr_mul_comm mat2K

theorem mat2K_innerDerivationEnd_apply_ne_zero :
    ((innerDerivationEnd ℤ mat2K :
      InfoGeometry.Algebra.NonAssocDerivation.derivations ℤ (Mat2 ℤ)) :
        Module.End ℤ (Mat2 ℤ)) mat2E01 ≠ 0 := by
  intro h
  have h01 := congrArg Mat2.a01 h
  change (2 : ℤ) = 0 at h01
  exact absurd h01 (by decide)

theorem mat2_lie_innerDerivationEnd_ne_zero :
    ⁅innerDerivationEnd ℤ mat2K, innerDerivationEnd ℤ mat2E01⁆ ≠ 0 := by
  intro h
  have h10 := congrArg
    (fun D : InfoGeometry.Algebra.NonAssocDerivation.derivations ℤ (Mat2 ℤ) =>
      ((D : Module.End ℤ (Mat2 ℤ)) mat2E10).a00) h
  change (2 : ℤ) = 0 at h10
  exact absurd h10 (by decide)

/-- Permutation involution unit `U = [[0, 1], [1, 0]]` in `(Mat2 ℤ)ˣ`. -/
def mat2FlipU : (Mat2 ℤ)ˣ where
  val := ⟨0, 1, 1, 0⟩
  inv := ⟨0, 1, 1, 0⟩
  val_inv := by ext <;> decide
  inv_val := by ext <;> decide

/-- Upper shear unit `W = [[1, 1], [0, 1]]` in `(Mat2 ℤ)ˣ`. -/
def mat2ShearW : (Mat2 ℤ)ˣ where
  val := ⟨1, 1, 0, 1⟩
  inv := ⟨1, -1, 0, 1⟩
  val_inv := by ext <;> decide
  inv_val := by ext <;> decide

theorem mat2FlipU_conj_mem_stateMetric :
    conjAlgEquivOfUnit ℤ mat2FlipU ∈
      stateMetricAutomorphismSubgroup (Mat2.tr (R := ℤ)) (Mat2.trMetric (R := ℤ)) :=
  conjAlgEquivOfUnit_mem_stateMetric_of_cyclic (Mat2.tr (R := ℤ)) Mat2.tr_mul_comm mat2FlipU

theorem mat2FlipU_conj_ne_one :
    conjAlgEquivOfUnit ℤ mat2FlipU ≠ 1 := by
  intro h
  have h01 := congrArg (fun φ : Mat2 ℤ ≃ₐ[ℤ] Mat2 ℤ => (φ mat2E01).a01) h
  change (0 : ℤ) = 1 at h01
  exact absurd h01 (by decide)

theorem mat2FlipU_conj_not_mem_fixingSubgroup :
    conjAlgEquivOfUnit ℤ mat2FlipU ∉
      InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
        (G := Mat2 ℤ ≃ₐ[ℤ] Mat2 ℤ) (A := Mat2 ℤ) {mat2E01} := by
  intro h
  have hfix : conjAlgEquivOfUnit ℤ mat2FlipU mat2E01 = mat2E01 := h mat2E01 rfl
  have h01 := congrArg Mat2.a01 hfix
  change (0 : ℤ) = 1 at h01
  exact absurd h01 (by decide)

theorem mat2ShearW_conj_mem_stateMetric :
    conjAlgEquivOfUnit ℤ mat2ShearW ∈
      stateMetricAutomorphismSubgroup (Mat2.tr (R := ℤ)) (Mat2.trMetric (R := ℤ)) :=
  conjAlgEquivOfUnit_mem_stateMetric_of_cyclic (Mat2.tr (R := ℤ)) Mat2.tr_mul_comm mat2ShearW

theorem mat2ShearW_conj_mem_fixingSubgroup :
    conjAlgEquivOfUnit ℤ mat2ShearW ∈
      InfoGeometry.Canonical.OperatorErlangenFixedPoints.fixingSubgroup
        (G := Mat2 ℤ ≃ₐ[ℤ] Mat2 ℤ) (A := Mat2 ℤ) {mat2E01} := by
  rw [conjAlgEquivOfUnit_mem_fixingSubgroup_iff]
  intro a ha
  rcases ha with rfl
  ext <;> decide

theorem mat2FlipU_mul_mat2ShearW_ne :
    mat2FlipU * mat2ShearW ≠ mat2ShearW * mat2FlipU := by
  intro h
  have h00 := congrArg (fun u : (Mat2 ℤ)ˣ => u.val.a00) h
  change (0 : ℤ) = 1 at h00
  exact absurd h00 (by decide)

theorem mat2FlipU_conj_mul_mat2ShearW_conj_ne :
    conjAlgEquivOfUnit ℤ mat2FlipU * conjAlgEquivOfUnit ℤ mat2ShearW ≠
      conjAlgEquivOfUnit ℤ mat2ShearW * conjAlgEquivOfUnit ℤ mat2FlipU := by
  intro h
  have h00 := congrArg (fun φ : Mat2 ℤ ≃ₐ[ℤ] Mat2 ℤ => (φ mat2E01).a00) h
  change (0 : ℤ) = 1 at h00
  exact absurd h00 (by decide)

end MatrixWitness

end InfoGeometry.OperatorAlgebra

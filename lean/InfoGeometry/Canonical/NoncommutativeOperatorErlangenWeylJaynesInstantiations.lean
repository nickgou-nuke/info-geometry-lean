/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import InfoGeometry.Canonical.NoncommutativeOperatorErlangenGrothendieckBridge
import InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov

/-!
# Constructive Erlangen–Jaynes–Weyl–Grothendieck Instantiations

Constructive instantiations wiring `NoncommutativeOperatorBridge` directly into:

1. **Koopman–Erlangen–Gromov Functoriality**:
   Lifts any `MulAction G X` to an `OperatorErlangenSystem R (X → R) G`, characterizes invariant
   observables as orbit-constant functions, restricts along any `ι : H →* G` (`SDiff`, `SL(3, ℝ)`),
   lifts equivariant coarse-grainings to `EquivariantAlgHom` and `SemigroupProjection`, and proves
   Gromov coarse-graining preserves `G`-invariant `AlgebraicState`s.
2. **Noncommutative `Aut_R(A, ω, g)` Erlangen System, Jaynes List Ensembles & `ConstructiveMat2`**:
   Constructs `OperatorErlangenSystem R A H` for any `H ≤ (A ≃ₐ[R] A)`, proves every state in
   `stateMetricAutomorphismSubgroup` is invariant in `OperatorErlangenSystem.IsStateInvariant`,
   proves finite `List`-based Jaynes empirical averages inherit both automorphism stabilization and
   modular centralizer Killing derivations, and builds an explicit 4-tuple noncommutative matrix
   ring `ConstructiveMat2 R` (`mat2E01 * mat2E10 ≠ mat2E10 * mat2E01`) where every inner
   derivation `ad_h` is a constructive operatorial Killing field for `(Tr, g_Tr)`.
3. **Constructive Grothendieck Completion of Forward-Time Flows ↔ Klein Footnote 8**:
   Completes `NonnegAddSubmonoid T` into `Additive (flowImageSubgroup Φ)` for any abelian
   1-parameter flow `Φ : Multiplicative T →* G`, proving constructive bijectivity whenever `Φ` is
   injective (and a full `AddEquiv` given any constructive time-coordinate retraction).
4. **Constructive Two-Sheet Weyl Scale Fibration & Swap-Involution Anomaly Cancellation**:
   Instantiates `kerFibrationFiberEquiv` and `kerFibrationTransport` for the two-sheet relative
   scale character `S × S →* S`, proves gauge-rescaling invariance, and proves that the relative
   readout `ω(a₊) - ω(a₋)` vanishes identically on the swap-even subalgebra.
5. **Constructive Functoriality & Product Splitting of `GrothendieckGroup`**:
   Proves uniqueness `grothendieckLift_unique`, functoriality (`grothendieckMap_id`,
   `grothendieckMap_comp`), and `GrothendieckGroup (M₁ × M₂) ≃+ GrothendieckGroup M₁ × GrothendieckGroup M₂`.

All definitions and proofs in this module are **100% constructive**: zero `Classical.choice`,
zero `noncomputable`, zero `sorry`, and zero custom axioms.
-/

set_option autoImplicit false

namespace InfoGeometry.Canonical.NoncommutativeOperatorInstantiations

open InfoGeometry.Canonical.NoncommutativeOperatorBridge
open InfoGeometry.OperatorAlgebra.ErlangenJaynesGromov

-- ============================================================================
-- SECTION 1: Koopman–Erlangen–Gromov Functorial Instantiation
-- ============================================================================

section KoopmanErlangenGromov

/-- Constructive Koopman `OperatorErlangenSystem` on the observable algebra `X → R`
    for any group `G` acting on a space `X`. -/
def koopmanErlangenSystem
    (R : Type*) [CommRing R]
    (G X : Type*) [Group G] [MulAction G X] :
    OperatorErlangenSystem R (X → R) G where
  act g := (koopmanHom R g).toAlgHom
  act_one f := by
    change koopmanPullback R (1 : G) f = f
    funext x
    change f ((1 : G)⁻¹ • x) = f x
    rw [inv_one, one_smul]
  act_mul g₁ g₂ f := by
    change koopmanPullback R (g₁ * g₂) f = koopmanPullback R g₁ (koopmanPullback R g₂ f)
    funext x
    change f ((g₁ * g₂)⁻¹ • x) = f (g₂⁻¹ • (g₁⁻¹ • x))
    rw [mul_inv_rev, mul_smul]

@[simp] theorem koopmanErlangenSystem_act_apply
    (R : Type*) [CommRing R] {G X : Type*} [Group G] [MulAction G X]
    (g : G) (f : X → R) (x : X) :
    (koopmanErlangenSystem R G X).act g f x = f (g⁻¹ • x) :=
  rfl

/-- An observable lies in the Koopman invariant subalgebra iff it is constant along `G`-orbits. -/
theorem mem_koopmanInvariantSubalgebra_iff
    (R : Type*) [CommRing R] {G X : Type*} [Group G] [MulAction G X]
    (f : X → R) :
    f ∈ (koopmanErlangenSystem R G X).invariantSubalgebra ↔
      ∀ (g : G) (x : X), f (g • x) = f x := by
  constructor
  · intro hf g x
    have hinv := hf g⁻¹
    have happ := congrFun hinv x
    change f ((g⁻¹)⁻¹ • x) = f x at happ
    rwa [inv_inv] at happ
  · intro h g
    funext x
    exact h g⁻¹ x

/-- Pullback restriction of an `OperatorErlangenSystem` along a symmetry subgroup/homomorphism
    `ι : H →* G` (e.g. `SDiff(E, μ) ↪ Diff(E)` or `SL(3, ℝ) → SDiff`). -/
def restrictErlangenSystem
    {R A G H : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Monoid G] [Monoid H]
    (E : OperatorErlangenSystem R A G) (ι : H →* G) :
    OperatorErlangenSystem R A H where
  act h := E.act (ι h)
  act_one a := by rw [map_one, E.act_one]
  act_mul h₁ h₂ a := by rw [map_mul, E.act_mul]

/-- Antitonicity of Erlangen invariants under restriction along `ι : H →* G`:
    smaller symmetry group yields a larger invariant observable subalgebra. -/
theorem invariantSubalgebra_le_restrict
    {R A G H : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Monoid G] [Monoid H]
    (E : OperatorErlangenSystem R A G) (ι : H →* G) :
    E.invariantSubalgebra ≤ (restrictErlangenSystem E ι).invariantSubalgebra :=
  fun _ ha h => ha (ι h)

/-- Pulling back a `G`-invariant state along `ι : H →* G` preserves state invariance. -/
theorem isStateInvariant_restrict
    {R A G H : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Monoid G] [Monoid H]
    (E : OperatorErlangenSystem R A G) (ι : H →* G)
    {ω : OperatorErlangenSystem.AlgebraicState (R := R) (A := A)}
    (hω : E.IsStateInvariant ω) :
    (restrictErlangenSystem E ι).IsStateInvariant ω :=
  fun h => hω (ι h)

/-- A `G`-equivariant coarse-graining map `π : X → Y` lifts constructively to an
    `EquivariantAlgHom` from target observables `Y → R` to source observables `X → R`. -/
def gromovEquivariantAlgHom
    (R : Type*) [CommRing R] {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (hπ : ∀ (g : G) (x : X), π (g • x) = g • π x) :
    OperatorErlangenSystem.EquivariantAlgHom
      (koopmanErlangenSystem R G Y)
      (koopmanErlangenSystem R G X) where
  toAlgHom := gromovCoarseGrainHom R π
  equivariant g f := (gromovCoarseGrain_intertwines_koopman R π hπ g f).symm

/-- Coarse-grained `G`-invariant observables map to source `G`-invariant observables. -/
theorem gromovEquivariantAlgHom_maps_invariant
    (R : Type*) [CommRing R] {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]
    (π : X → Y) (hπ : ∀ (g : G) (x : X), π (g • x) = g • π x)
    {f : Y → R}
    (hf : (koopmanErlangenSystem R G Y).IsObservableInvariant f) :
    (koopmanErlangenSystem R G X).IsObservableInvariant
      ((gromovEquivariantAlgHom R π hπ) f) :=
  (gromovEquivariantAlgHom R π hπ).map_invariant hf

/-- A `G`-equivariant idempotent map `π : X → X` lifts constructively to a Gromov
    `SemigroupProjection` on the Koopman observable algebra. -/
def gromovSemigroupProjection
    (R : Type*) [CommRing R] {G X : Type*} [Group G] [MulAction G X]
    (π : X → X)
    (hidem : ∀ x : X, π (π x) = π x)
    (hπ : ∀ (g : G) (x : X), π (g • x) = g • π x) :
    (koopmanErlangenSystem R G X).SemigroupProjection where
  project := gromovCoarseGrainHom R π
  idempotent f := by
    funext x
    change f (π (π x)) = f (π x)
    rw [hidem x]
  equivariant g f := (gromovCoarseGrain_intertwines_koopman R π hπ g f).symm

/-- Projecting a `G`-invariant `AlgebraicState` by a Gromov `SemigroupProjection`
    constructively yields a `G`-invariant `AlgebraicState`. -/
theorem gromovSemigroupProjection_projectState_invariant
    {R A S : Type*} [CommSemiring R] [Semiring A] [Algebra R A] [Monoid S]
    {E : OperatorErlangenSystem R A S}
    (P : E.SemigroupProjection)
    {ω : OperatorErlangenSystem.AlgebraicState (R := R) (A := A)}
    (hω : E.IsStateInvariant ω) :
    E.IsStateInvariant (P.projectState ω) := by
  rw [OperatorErlangenSystem.stateInvariant_iff_eval] at hω ⊢
  intro s a
  change ω (P.project (E.act s a)) = ω (P.project a)
  rw [P.equivariant s a]
  exact hω s (P.project a)

end KoopmanErlangenGromov

-- ============================================================================
-- SECTION 2: Noncommutative `Aut_R(A, ω, g)` Erlangen, List Jaynes & `Mat₂`
-- ============================================================================

section NoncommutativeAutJaynesMatrix

section AbstractAut

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Any subgroup `H ≤ Aut_R(A)` of algebra automorphisms acts as an `OperatorErlangenSystem`
    on the genuine noncommutative ring `A`. -/
def autSubgroupErlangenSystem (H : Subgroup (A ≃ₐ[R] A)) :
    OperatorErlangenSystem R A H where
  act α := α.1.toAlgHom
  act_one _ := rfl
  act_mul _ _ _ := rfl

attribute [local instance] autStateAction autMetricAction

/-- Any normalized algebraic state `ω` and bilinear metric `g` are preserved by the
    noncommutative Erlangen stabilizer subgroup `Aut_R(A, ω, g)`. -/
theorem stateMetricSubgroup_isStateInvariant
    (ω : OperatorErlangenSystem.AlgebraicState (R := R) (A := A))
    (g : A →ₗ[R] A →ₗ[R] R) :
    (autSubgroupErlangenSystem (stateMetricAutomorphismSubgroup R A ω.toLinearMap g)).IsStateInvariant
      ω := by
  rw [OperatorErlangenSystem.stateInvariant_iff_eval]
  intro α a
  have hω : α.1 ∈ _root_.fixingSubgroup (A ≃ₐ[R] A) {ω.toLinearMap} := α.2.1
  have hfix : ∀ x : A, ω (α.1.symm x) = ω x := fun x =>
    congrArg (fun f : A →ₗ[R] R => f x) (hω ⟨ω.toLinearMap, rfl⟩)
  have happ := hfix (α.1 a)
  rw [AlgEquiv.symm_apply_apply] at happ
  exact happ.symm

/-- Constructive proof that every operator in `stateCentralizer R A ω` induces an operatorial
    Killing field for `(ω, gnsBilinear ω)` with zero `Classical.choice`. -/
theorem innerDeriv_isKilling_of_mem_stateCentralizer
    (ω : A →ₗ[R] R) {h : A} (hh : h ∈ stateCentralizer R A ω) :
    IsOperatorialKillingField R A ω (gnsBilinear R A ω) (NoncommDerivation.innerDeriv (R := R) h) := by
  refine ⟨fun a => ?_, fun x y => ?_⟩
  · rw [NoncommDerivation.innerDeriv_apply, sub_eq_add_neg, ω.map_add, ω.map_neg, hh a,
      add_neg_cancel]
  · change ω ((h * x - x * h) * y) + ω (x * (h * y - y * h)) = 0
    rw [← ω.map_add]
    have key : (h * x - x * h) * y + x * (h * y - y * h) = h * (x * y) + -((x * y) * h) := by
      rw [sub_mul, mul_sub]
      simp only [mul_assoc, sub_eq_add_neg]
      abel
    rw [key, ω.map_add, ω.map_neg, hh (x * y), add_neg_cancel]

/-- Constructive recursive sum of a finite list of linear functionals (avoiding `Fintype`). -/
def listSumLinearMaps : List (A →ₗ[R] R) → (A →ₗ[R] R)
  | [] => 0
  | ω :: ωs => ω + listSumLinearMaps ωs

@[simp] theorem listSumLinearMaps_nil :
    listSumLinearMaps (R := R) (A := A) [] = 0 := rfl

@[simp] theorem listSumLinearMaps_cons (ω : A →ₗ[R] R) (ωs : List (A →ₗ[R] R)) :
    listSumLinearMaps (ω :: ωs) = ω + listSumLinearMaps ωs := rfl

@[simp] theorem listSumLinearMaps_apply (sample : List (A →ₗ[R] R)) (a : A) :
    listSumLinearMaps sample a = (sample.map (fun ω => ω a)).sum := by
  induction sample with
  | nil => rfl
  | cons ω ωs ih =>
    change ω a + listSumLinearMaps ωs a = ω a + (ωs.map (fun f => f a)).sum
    rw [ih]

/-- Normalized unit evaluation of `listSumLinearMaps` over a list of `AlgebraicState`s. -/
theorem listSumLinearMaps_states_one
    (sample : List (OperatorErlangenSystem.AlgebraicState (R := R) (A := A))) :
    listSumLinearMaps (sample.map (fun ω => ω.toLinearMap)) (1 : A) = (sample.length : R) := by
  induction sample with
  | nil => exact Nat.cast_zero.symm
  | cons ω ωs ih =>
    change ω (1 : A) + listSumLinearMaps (ωs.map (fun s => s.toLinearMap)) (1 : A) =
      ((ωs.length + 1 : ℕ) : R)
    rw [ω.map_one, ih, Nat.cast_add, Nat.cast_one, add_comm]

/-- Constructive Jaynes empirical weighted functional over a list of sample functionals. -/
def listWeightedFunctional (weight : R) (sample : List (A →ₗ[R] R)) : A →ₗ[R] R :=
  weight • listSumLinearMaps sample

@[simp] theorem listWeightedFunctional_apply
    (weight : R) (sample : List (A →ₗ[R] R)) (a : A) :
    listWeightedFunctional weight sample a = weight * listSumLinearMaps sample a :=
  rfl

/-- Constructive Jaynes empirical normalized `AlgebraicState` over a list of sampled states. -/
def listWeightedState
    (weight : R)
    (sample : List (OperatorErlangenSystem.AlgebraicState (R := R) (A := A)))
    (hweight : weight * (sample.length : R) = 1) :
    OperatorErlangenSystem.AlgebraicState (R := R) (A := A) where
  toLinearMap := listWeightedFunctional weight (sample.map (fun ω => ω.toLinearMap))
  map_one := by
    rw [listWeightedFunctional_apply, listSumLinearMaps_states_one, hweight]

/-- Any automorphism `α` stabilizing every functional in `sample` stabilizes the weighted
    Jaynes empirical functional constructively. -/
theorem listWeightedFunctional_stabilized_by_all
    (weight : R)
    (sample : List (A →ₗ[R] R))
    (α : A ≃ₐ[R] A)
    (hα : ∀ ω ∈ sample, α ∈ _root_.fixingSubgroup (A ≃ₐ[R] A) {ω}) :
    (listWeightedFunctional weight sample).comp α.symm.toLinearMap =
      listWeightedFunctional weight sample := by
  ext a
  change weight * listSumLinearMaps sample (α.symm a) = weight * listSumLinearMaps sample a
  congr 1
  induction sample with
  | nil => rfl
  | cons ω ωs ih =>
    change ω (α.symm a) + listSumLinearMaps ωs (α.symm a) = ω a + listSumLinearMaps ωs a
    have hhead : ω (α.symm a) = ω a :=
      congrArg (fun f : A →ₗ[R] R => f a) ((hα ω List.mem_cons_self) ⟨ω, rfl⟩)
    have htail : listSumLinearMaps ωs (α.symm a) = listSumLinearMaps ωs a :=
      ih fun η hη => hα η (List.mem_cons_of_mem ω hη)
    rw [hhead, htail]

/-- Every operator `h` in the modular centralizer of every sample functional lies in the
    modular centralizer of their Jaynes weighted average. -/
theorem mem_stateCentralizer_listWeighted_of_forall
    (weight : R)
    (sample : List (A →ₗ[R] R))
    {h : A}
    (hh : ∀ ω ∈ sample, h ∈ stateCentralizer R A ω) :
    h ∈ stateCentralizer R A (listWeightedFunctional weight sample) := by
  intro a
  change weight * listSumLinearMaps sample (h * a) = weight * listSumLinearMaps sample (a * h)
  congr 1
  induction sample with
  | nil => rfl
  | cons ω ωs ih =>
    change ω (h * a) + listSumLinearMaps ωs (h * a) = ω (a * h) + listSumLinearMaps ωs (a * h)
    have hhead : ω (h * a) = ω (a * h) := hh ω List.mem_cons_self a
    have htail : listSumLinearMaps ωs (h * a) = listSumLinearMaps ωs (a * h) :=
      ih fun η hη => hh η (List.mem_cons_of_mem ω hη)
    rw [hhead, htail]

/-- Every operator `h` lying in the modular centralizer of every sample functional generates a
    constructive operatorial Killing derivation for both the Jaynes empirical functional and its
    induced GNS bilinear metric. -/
theorem innerDeriv_isKilling_listWeighted_of_forall
    (weight : R)
    (sample : List (A →ₗ[R] R))
    {h : A}
    (hh : ∀ ω ∈ sample, h ∈ stateCentralizer R A ω) :
    IsOperatorialKillingField R A
      (listWeightedFunctional weight sample)
      (gnsBilinear R A (listWeightedFunctional weight sample))
      (NoncommDerivation.innerDeriv (R := R) h) :=
  innerDeriv_isKilling_of_mem_stateCentralizer
    (listWeightedFunctional weight sample)
    (mem_stateCentralizer_listWeighted_of_forall weight sample hh)

end AbstractAut

section ConstructiveMatrix2

/-- Constructive 2×2 matrix algebra `ConstructiveMat2 R` requiring zero `Fintype` or choice. -/
@[ext]
structure ConstructiveMat2 (R : Type*) where
  a00 : R
  a01 : R
  a10 : R
  a11 : R

namespace ConstructiveMat2

section Ops

variable {R : Type*} [CommRing R]

instance : Zero (ConstructiveMat2 R) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (ConstructiveMat2 R) := ⟨⟨1, 0, 0, 1⟩⟩

instance : Add (ConstructiveMat2 R) :=
  ⟨fun X Y => ⟨X.a00 + Y.a00, X.a01 + Y.a01, X.a10 + Y.a10, X.a11 + Y.a11⟩⟩

instance : Neg (ConstructiveMat2 R) :=
  ⟨fun X => ⟨-X.a00, -X.a01, -X.a10, -X.a11⟩⟩

instance : Sub (ConstructiveMat2 R) :=
  ⟨fun X Y => ⟨X.a00 - Y.a00, X.a01 - Y.a01, X.a10 - Y.a10, X.a11 - Y.a11⟩⟩

instance : Mul (ConstructiveMat2 R) :=
  ⟨fun X Y =>
    ⟨X.a00 * Y.a00 + X.a01 * Y.a10, X.a00 * Y.a01 + X.a01 * Y.a11,
     X.a10 * Y.a00 + X.a11 * Y.a10, X.a10 * Y.a01 + X.a11 * Y.a11⟩⟩

instance : SMul R (ConstructiveMat2 R) :=
  ⟨fun r X => ⟨r * X.a00, r * X.a01, r * X.a10, r * X.a11⟩⟩

instance : NatCast (ConstructiveMat2 R) := ⟨fun n => ⟨n, 0, 0, n⟩⟩
instance : IntCast (ConstructiveMat2 R) := ⟨fun n => ⟨n, 0, 0, n⟩⟩

private theorem zero_a00 : (0 : ConstructiveMat2 R).a00 = 0 := rfl
private theorem zero_a01 : (0 : ConstructiveMat2 R).a01 = 0 := rfl
private theorem zero_a10 : (0 : ConstructiveMat2 R).a10 = 0 := rfl
private theorem zero_a11 : (0 : ConstructiveMat2 R).a11 = 0 := rfl
private theorem one_a00 : (1 : ConstructiveMat2 R).a00 = 1 := rfl
private theorem one_a01 : (1 : ConstructiveMat2 R).a01 = 0 := rfl
private theorem one_a10 : (1 : ConstructiveMat2 R).a10 = 0 := rfl
private theorem one_a11 : (1 : ConstructiveMat2 R).a11 = 1 := rfl
private theorem add_a00 (X Y : ConstructiveMat2 R) : (X + Y).a00 = X.a00 + Y.a00 := rfl
private theorem add_a01 (X Y : ConstructiveMat2 R) : (X + Y).a01 = X.a01 + Y.a01 := rfl
private theorem add_a10 (X Y : ConstructiveMat2 R) : (X + Y).a10 = X.a10 + Y.a10 := rfl
private theorem add_a11 (X Y : ConstructiveMat2 R) : (X + Y).a11 = X.a11 + Y.a11 := rfl
private theorem mul_a00 (X Y : ConstructiveMat2 R) :
    (X * Y).a00 = X.a00 * Y.a00 + X.a01 * Y.a10 := rfl
private theorem mul_a01 (X Y : ConstructiveMat2 R) :
    (X * Y).a01 = X.a00 * Y.a01 + X.a01 * Y.a11 := rfl
private theorem mul_a10 (X Y : ConstructiveMat2 R) :
    (X * Y).a10 = X.a10 * Y.a00 + X.a11 * Y.a10 := rfl
private theorem mul_a11 (X Y : ConstructiveMat2 R) :
    (X * Y).a11 = X.a10 * Y.a01 + X.a11 * Y.a11 := rfl
private theorem smul_a00 (r : R) (X : ConstructiveMat2 R) : (r • X).a00 = r * X.a00 := rfl
private theorem smul_a01 (r : R) (X : ConstructiveMat2 R) : (r • X).a01 = r * X.a01 := rfl
private theorem smul_a10 (r : R) (X : ConstructiveMat2 R) : (r • X).a10 = r * X.a10 := rfl
private theorem smul_a11 (r : R) (X : ConstructiveMat2 R) : (r • X).a11 = r * X.a11 := rfl

instance : Ring (ConstructiveMat2 R) where
  add_assoc X Y Z := by ext <;> exact add_assoc _ _ _
  zero_add X := by ext <;> exact zero_add _
  add_zero X := by ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel X := by ext <;> exact neg_add_cancel _
  add_comm X Y := by ext <;> exact add_comm _ _
  sub_eq_add_neg X Y := by ext <;> exact sub_eq_add_neg _ _
  mul_assoc X Y Z := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11] <;> ring
  one_mul X := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11, one_a00, one_a01, one_a10, one_a11] <;> ring
  mul_one X := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11, one_a00, one_a01, one_a10, one_a11] <;> ring
  zero_mul X := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11, zero_a00, zero_a01, zero_a10, zero_a11] <;> ring
  mul_zero X := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11, zero_a00, zero_a01, zero_a10, zero_a11] <;> ring
  left_distrib X Y Z := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11, add_a00, add_a01, add_a10, add_a11] <;> ring
  right_distrib X Y Z := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11, add_a00, add_a01, add_a10, add_a11] <;> ring
  npow := npowRec
  natCast_zero := by
    ext
    · exact Nat.cast_zero
    · rfl
    · rfl
    · exact Nat.cast_zero
  natCast_succ n := by
    ext
    · exact Nat.cast_succ n
    · exact (add_zero 0).symm
    · exact (add_zero 0).symm
    · exact Nat.cast_succ n
  intCast_ofNat n := by
    ext
    · exact Int.cast_natCast n
    · rfl
    · rfl
    · exact Int.cast_natCast n
  intCast_negSucc n := by
    ext
    · exact Int.cast_negSucc n
    · exact neg_zero.symm
    · exact neg_zero.symm
    · exact Int.cast_negSucc n

instance : Algebra R (ConstructiveMat2 R) where
  algebraMap :=
    { toFun := fun r => ⟨r, 0, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => by
        ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11] <;> ring
      map_zero' := rfl
      map_add' := fun r s => by
        ext <;> simp only [add_a00, add_a01, add_a10, add_a11] <;> ring }
  smul_def' r X := by
    ext <;> simp only [smul_a00, smul_a01, smul_a10, smul_a11, mul_a00, mul_a01, mul_a10, mul_a11,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring
  commutes' r X := by
    ext <;> simp only [mul_a00, mul_a01, mul_a10, mul_a11,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk] <;> ring

end Ops

/-- Matrix unit `E₀₁ ∈ ConstructiveMat2 ℤ`. -/
def mat2IntE01 : ConstructiveMat2 ℤ := ⟨0, 1, 0, 0⟩

/-- Matrix unit `E₁₀ ∈ ConstructiveMat2 ℤ`. -/
def mat2IntE10 : ConstructiveMat2 ℤ := ⟨0, 0, 1, 0⟩

/-- Genuine constructive noncommutativity witness in `ConstructiveMat2 ℤ` (zero axioms). -/
theorem mat2Int_noncomm : mat2IntE01 * mat2IntE10 ≠ mat2IntE10 * mat2IntE01 := by
  intro h
  have h00 := congrArg ConstructiveMat2.a00 h
  change (1 : ℤ) = (0 : ℤ) at h00
  exact Nat.noConfusion (Int.ofNat.inj h00)

/-- Non-vanishing constructive inner derivation witness: `ad(E₀₁)(E₁₀) ≠ 0`. -/
theorem mat2Int_innerDeriv_nonvanishing :
    NoncommDerivation.innerDeriv (R := ℤ) mat2IntE01 mat2IntE10 ≠ 0 := by
  intro h
  have h00 := congrArg ConstructiveMat2.a00 h
  change (1 : ℤ) = (0 : ℤ) at h00
  exact Nat.noConfusion (Int.ofNat.inj h00)

/-- Constructive trace functional `Tr : ConstructiveMat2 R →ₗ[R] R`. -/
def mat2TraceLinearMap (R : Type*) [CommRing R] : ConstructiveMat2 R →ₗ[R] R where
  toFun M := M.a00 + M.a11
  map_add' M N := by
    change (M.a00 + N.a00) + (M.a11 + N.a11) = (M.a00 + M.a11) + (N.a00 + N.a11)
    abel
  map_smul' r M := by
    change r * M.a00 + r * M.a11 = r * (M.a00 + M.a11)
    rw [mul_add]

/-- Every matrix `h ∈ ConstructiveMat2 R` belongs constructively to `stateCentralizer` of `Tr`. -/
theorem mem_stateCentralizer_mat2Trace
    (R : Type*) [CommRing R] (h : ConstructiveMat2 R) :
    h ∈ stateCentralizer R (ConstructiveMat2 R) (mat2TraceLinearMap R) := by
  intro a
  change (h.a00 * a.a00 + h.a01 * a.a10) + (h.a10 * a.a01 + h.a11 * a.a11) =
    (a.a00 * h.a00 + a.a01 * h.a10) + (a.a10 * h.a01 + a.a11 * h.a11)
  ring

/-- Every matrix `h ∈ ConstructiveMat2 R` induces a genuine constructive operatorial Killing
    derivation for `(Tr, g_Tr)` with zero `Classical.choice`. -/
theorem mat2_innerDeriv_isKilling_trace
    (R : Type*) [CommRing R] (h : ConstructiveMat2 R) :
    IsOperatorialKillingField R (ConstructiveMat2 R)
      (mat2TraceLinearMap R)
      (gnsBilinear R (ConstructiveMat2 R) (mat2TraceLinearMap R))
      (NoncommDerivation.innerDeriv (R := R) h) :=
  innerDeriv_isKilling_of_mem_stateCentralizer
    (mat2TraceLinearMap R) (mem_stateCentralizer_mat2Trace R h)

end ConstructiveMat2

end ConstructiveMatrix2

end NoncommutativeAutJaynesMatrix

-- ============================================================================
-- SECTION 3: Grothendieck Completion of Forward-Time Flows ↔ Klein Footnote 8
-- ============================================================================

section ForwardFlowGrothendieck

/-- Constructive image subgroup of a flow homomorphism `Φ : Multiplicative T →* G`, avoiding
    Mathlib's `MonoidHom.range` (which pulls `Classical.choice`). -/
def flowImageSubgroup
    {T G : Type*} [AddCommGroup T] [Group G]
    (Φ : Multiplicative T →* G) : Subgroup G where
  carrier := { g : G | ∃ t : Multiplicative T, Φ t = g }
  one_mem' := ⟨1, Φ.map_one⟩
  mul_mem' := by rintro _ _ ⟨t₁, rfl⟩ ⟨t₂, rfl⟩; exact ⟨t₁ * t₂, Φ.map_mul t₁ t₂⟩
  inv_mem' := by rintro _ ⟨t, rfl⟩; exact ⟨t⁻¹, Φ.map_inv t⟩

/-- Constructive commutative group structure on `flowImageSubgroup Φ`. -/
@[instance_reducible]
def rangeCommGroup
    {T G : Type*} [AddCommGroup T] [Group G]
    (Φ : Multiplicative T →* G) :
    CommGroup (flowImageSubgroup Φ) where
  mul_comm a b := by
    rcases a.2 with ⟨t₁, ht₁⟩
    rcases b.2 with ⟨t₂, ht₂⟩
    apply Subtype.ext
    change a.1 * b.1 = b.1 * a.1
    rw [← ht₁, ← ht₂, ← Φ.map_mul, ← Φ.map_mul, mul_comm t₁ t₂]

attribute [local instance] rangeCommGroup

/-- The irreversible forward-time semigroup homomorphism from `NonnegAddSubmonoid T`
    into the abelianized flow image `Additive (flowImageSubgroup Φ)`. -/
def forwardFlowAddHom
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) :
    NonnegAddSubmonoid T →+ Additive (flowImageSubgroup Φ) where
  toFun t := Additive.ofMul ⟨Φ (Multiplicative.ofAdd t.1), Multiplicative.ofAdd t.1, rfl⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change Φ (Multiplicative.ofAdd (0 : T)) = 1
    exact Φ.map_one
  map_add' t₁ t₂ := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change Φ (Multiplicative.ofAdd (t₁.1 + t₂.1)) =
      Φ (Multiplicative.ofAdd t₁.1) * Φ (Multiplicative.ofAdd t₂.1)
    rw [ofAdd_add, Φ.map_mul]

/-- Constructive universal Grothendieck lift from `GrothendieckGroup (NonnegAddSubmonoid T)`
    to `Additive (flowImageSubgroup Φ)`. -/
def grothendieckForwardFlowLift
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) :
    GrothendieckGroup (NonnegAddSubmonoid T) →+ Additive (flowImageSubgroup Φ) :=
  GrothendieckGroup.lift (forwardFlowAddHom Φ)

/-- Explicit formula evaluating `grothendieckForwardFlowLift Φ` on `mk a b`. -/
theorem grothendieckForwardFlowLift_mk
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G)
    (a b : NonnegAddSubmonoid T) :
    (grothendieckForwardFlowLift Φ (GrothendieckGroup.mk a b)).toMul.1 =
      Φ (Multiplicative.ofAdd (a.1 - b.1)) := by
  have hsub : grothendieckForwardFlowLift Φ (GrothendieckGroup.mk a b) =
      forwardFlowAddHom Φ a + (-(forwardFlowAddHom Φ b)) := by
    rw [← sub_eq_add_neg]
    rfl
  rw [hsub, toMul_add, toMul_neg]
  change Φ (Multiplicative.ofAdd a.1) * (Φ (Multiplicative.ofAdd b.1))⁻¹ =
    Φ (Multiplicative.ofAdd (a.1 - b.1))
  rw [sub_eq_add_neg, ofAdd_add, Φ.map_mul, ofAdd_neg, Φ.map_inv]

/-- **Klein Footnote 8 Recovery (Constructive Surjectivity)**: Every element in `flowImageSubgroup Φ`
    (including backward-time inverses) lies constructively in the image of the
    Grothendieck group completion of `NonnegAddSubmonoid T`. -/
theorem grothendieckForwardFlowLift_surjective
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G) :
    Function.Surjective (grothendieckForwardFlowLift Φ) := by
  rintro ⟨_, ⟨t, rfl⟩⟩
  refine ⟨(grothendieckCompletionNonnegEquiv T).symm (Multiplicative.toAdd t), ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  change (grothendieckForwardFlowLift Φ
    (GrothendieckGroup.mk
      ⟨max (Multiplicative.toAdd t) 0, le_max_right _ _⟩
      ⟨max (-(Multiplicative.toAdd t)) 0, le_max_right _ _⟩)).toMul.1 = Φ t
  rw [grothendieckForwardFlowLift_mk]
  have hmax : max (Multiplicative.toAdd t) 0 - max (-(Multiplicative.toAdd t)) 0 =
      Multiplicative.toAdd t :=
    (grothendieckCompletionNonnegEquiv T).right_inv (Multiplicative.toAdd t)
  rw [hmax, ofAdd_toAdd]

/-- Constructive injectivity when `Φ` is an injective 1-parameter flow. -/
theorem grothendieckForwardFlowLift_injective_of_injective
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G)
    (hΦ : Function.Injective Φ) :
    Function.Injective (grothendieckForwardFlowLift Φ) := by
  intro x y hxy
  refine Quotient.inductionOn₂ x y (fun p q hpq => ?_) hxy
  change grothendieckForwardFlowLift Φ (GrothendieckGroup.mk p.1 p.2) =
      grothendieckForwardFlowLift Φ (GrothendieckGroup.mk q.1 q.2) at hpq
  have hval : Φ (Multiplicative.ofAdd (p.1.1 - p.2.1)) =
      Φ (Multiplicative.ofAdd (q.1.1 - q.2.1)) := by
    have h1 := grothendieckForwardFlowLift_mk Φ p.1 p.2
    have h2 := grothendieckForwardFlowLift_mk Φ q.1 q.2
    have hmul : (grothendieckForwardFlowLift Φ (GrothendieckGroup.mk p.1 p.2)).toMul.1 =
        (grothendieckForwardFlowLift Φ (GrothendieckGroup.mk q.1 q.2)).toMul.1 :=
      congrArg (fun z : Additive (flowImageSubgroup Φ) => z.toMul.1) hpq
    exact h1.symm.trans (hmul.trans h2)
  have hadd : p.1.1 - p.2.1 = q.1.1 - q.2.1 :=
    Multiplicative.ofAdd.injective (hΦ hval)
  apply Quotient.sound
  refine ⟨0, Subtype.ext ?_⟩
  change p.1.1 + q.2.1 + 0 = q.1.1 + p.2.1 + 0
  rw [add_zero, add_zero, ← sub_eq_sub_iff_add_eq_add]
  exact hadd

/-- Constructive bijectivity of `grothendieckForwardFlowLift Φ` for any injective flow `Φ`. -/
theorem grothendieckForwardFlowLift_bijective_of_injective
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G)
    (hΦ : Function.Injective Φ) :
    Function.Bijective (grothendieckForwardFlowLift Φ) :=
  ⟨grothendieckForwardFlowLift_injective_of_injective Φ hΦ,
   grothendieckForwardFlowLift_surjective Φ⟩

/-- Given any constructive time-coordinate retraction `timeOf : flowImageSubgroup Φ → T`, the
    Grothendieck completion of `NonnegAddSubmonoid T` is constructively isomorphic (`≃+`) to
    `Additive (flowImageSubgroup Φ)`. -/
def grothendieckForwardFlowEquivOfRetraction
    {T G : Type*} [AddCommGroup T] [LinearOrder T] [IsOrderedAddMonoid T] [Group G]
    (Φ : Multiplicative T →* G)
    (hΦ : Function.Injective Φ)
    (timeOf : flowImageSubgroup Φ → T)
    (htime : ∀ x : flowImageSubgroup Φ, Φ (Multiplicative.ofAdd (timeOf x)) = x.1) :
    GrothendieckGroup (NonnegAddSubmonoid T) ≃+ Additive (flowImageSubgroup Φ) where
  toFun := grothendieckForwardFlowLift Φ
  invFun := fun x => (grothendieckCompletionNonnegEquiv T).symm (timeOf x.toMul)
  left_inv := fun g => by
    apply grothendieckForwardFlowLift_injective_of_injective Φ hΦ
    refine Quotient.inductionOn g fun p => ?_
    apply Additive.toMul.injective
    apply Subtype.ext
    change (grothendieckForwardFlowLift Φ
        (GrothendieckGroup.mk
          ⟨max (timeOf (grothendieckForwardFlowLift Φ (GrothendieckGroup.mk p.1 p.2)).toMul) 0,
            le_max_right _ _⟩
          ⟨max (-(timeOf (grothendieckForwardFlowLift Φ (GrothendieckGroup.mk p.1 p.2)).toMul)) 0,
            le_max_right _ _⟩)).toMul.1 =
      (grothendieckForwardFlowLift Φ (GrothendieckGroup.mk p.1 p.2)).toMul.1
    rw [grothendieckForwardFlowLift_mk]
    have hmax : max (timeOf (grothendieckForwardFlowLift Φ
          (GrothendieckGroup.mk p.1 p.2)).toMul) 0 -
        max (-(timeOf (grothendieckForwardFlowLift Φ
          (GrothendieckGroup.mk p.1 p.2)).toMul)) 0 =
        timeOf (grothendieckForwardFlowLift Φ
          (GrothendieckGroup.mk p.1 p.2)).toMul :=
      (grothendieckCompletionNonnegEquiv T).right_inv _
    rw [hmax, htime]
  right_inv := fun x => by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (grothendieckForwardFlowLift Φ
      (GrothendieckGroup.mk
        ⟨max (timeOf x.toMul) 0, le_max_right _ _⟩
        ⟨max (-(timeOf x.toMul)) 0, le_max_right _ _⟩)).toMul.1 = x.toMul.1
    rw [grothendieckForwardFlowLift_mk]
    have hmax : max (timeOf x.toMul) 0 - max (-(timeOf x.toMul)) 0 = timeOf x.toMul :=
      (grothendieckCompletionNonnegEquiv T).right_inv (timeOf x.toMul)
    rw [hmax, htime x.toMul]
  map_add' := (grothendieckForwardFlowLift Φ).map_add

end ForwardFlowGrothendieck

-- ============================================================================
-- SECTION 4: Two-Sheet Weyl Scale Fibration & Swap-Involution Anomaly
-- ============================================================================

section TwoSheetWeylFibrationAndSwap

/-- Two-sheet relative Weyl character `(s₊, s₋) ↦ s₊ * s₋⁻¹` for any commutative scale group `S`. -/
def twoSheetRelativeChar (S : Type*) [CommGroup S] : (S × S) →* S where
  toFun p := p.1 * p.2⁻¹
  map_one' := by simp
  map_mul' p q := by
    change (p.1 * q.1) * (p.2 * q.2)⁻¹ = (p.1 * p.2⁻¹) * (q.1 * q.2⁻¹)
    rw [mul_inv, mul_mul_mul_comm]

/-- Common-mode Weyl square character `(s₊, s₋) ↦ s₊ * s₋`. -/
def twoSheetCommonSquareChar (S : Type*) [CommGroup S] : (S × S) →* S where
  toFun p := p.1 * p.2
  map_one' := by simp
  map_mul' p q := by
    change (p.1 * q.1) * (p.2 * q.2) = (p.1 * p.2) * (q.1 * q.2)
    rw [mul_mul_mul_comm]

/-- A two-sheet scale pair lies in `ker (twoSheetRelativeChar S)` iff it is gauge-balanced
    (`s₊ = s₋`). -/
theorem mem_twoSheetRelativeChar_ker_iff {S : Type*} [CommGroup S] (p : S × S) :
    p ∈ (twoSheetRelativeChar S).ker ↔ p.1 = p.2 := by
  change p.1 * p.2⁻¹ = 1 ↔ p.1 = p.2
  exact mul_inv_eq_one

/-- Common-mode Weyl gauge rescaling `(w * s₊, w * s₋)` preserves the relative scale character. -/
theorem twoSheetRelativeChar_gaugeInvariant {S : Type*} [CommGroup S] (w : S) (p : S × S) :
    twoSheetRelativeChar S (w * p.1, w * p.2) = twoSheetRelativeChar S p := by
  change (w * p.1) * (w * p.2)⁻¹ = p.1 * p.2⁻¹
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

/-- Explicit Grothendieck fiber equivalence for the two-sheet relative Weyl character. -/
def twoSheetRelativeFiberEquiv {S : Type*} [CommGroup S] (p : S × S) :
    (twoSheetRelativeChar S).ker ≃ { x : S × S // twoSheetRelativeChar S x = twoSheetRelativeChar S p } :=
  kerFibrationFiberEquiv (twoSheetRelativeChar S) p

/-- Equivariant fiber transport along any two-sheet scale pair `g : S × S`. -/
def twoSheetRelativeFiberTransport {S : Type*} [CommGroup S] (g p : S × S) :
    { x : S × S // twoSheetRelativeChar S x = twoSheetRelativeChar S p } ≃
      { y : S × S // twoSheetRelativeChar S y = twoSheetRelativeChar S (g * p) } :=
  kerFibrationTransport (twoSheetRelativeChar S) g p

/-- Constructive sheet-swap `ℤ/2`-involution `(a, b) ↦ (b, a)` on a doubled operator ring `A × A`. -/
def twoSheetSwapAut (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    (A × A) ≃ₐ[R] (A × A) where
  toFun p := (p.2, p.1)
  invFun p := (p.2, p.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] theorem twoSheetSwapAut_apply (R A : Type*) [CommRing R] [Ring A] [Algebra R A]
    (a b : A) :
    twoSheetSwapAut R A (a, b) = (b, a) :=
  rfl

theorem mem_evenSubalgebra_twoSheetSwap_iff
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A × A) :
    x ∈ evenSubalgebra (twoSheetSwapAut R A) ↔ x.1 = x.2 := by
  change (x.2, x.1) = (x.1, x.2) ↔ x.1 = x.2
  constructor
  · intro h; exact (congrArg Prod.fst h).symm
  · intro h; exact Prod.ext h.symm h

theorem mem_oddSubmodule_twoSheetSwap_iff
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (x : A × A) :
    x ∈ oddSubmodule (twoSheetSwapAut R A) ↔ x.2 = -x.1 := by
  change (x.2, x.1) = (-x.1, -x.2) ↔ x.2 = -x.1
  constructor
  · intro h; exact congrArg Prod.fst h
  · intro h
    refine Prod.ext h ?_
    calc x.1 = -(-x.1) := (neg_neg x.1).symm
      _ = -x.2 := by rw [← h]

/-- Relative two-sheet functional `ω_rel(a₊, a₋) = ω(a₊) - ω(a₋)`. -/
def twoSheetRelativeFunctional
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) : (A × A) →ₗ[R] R where
  toFun p := ω p.1 - ω p.2
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, map_smul, RingHom.id_apply, smul_sub]

theorem twoSheetRelativeFunctional_isOdd
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) (x : A × A) :
    twoSheetRelativeFunctional ω (twoSheetSwapAut R A x) = -(twoSheetRelativeFunctional ω x) := by
  change ω x.2 - ω x.1 = -(ω x.1 - ω x.2)
  exact (neg_sub (ω x.1) (ω x.2)).symm

/-- Constructive Krein–Weyl anomaly cancellation on balanced two-sheet observables
    (instantiating `odd_functional_eq_zero_on_even` when `2` is invertible). -/
theorem twoSheetRelativeFunctional_eq_zero_on_even_inv2
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A] [Invertible (2 : R)]
    (ω : A →ₗ[R] R) {x : A × A} (hx : x ∈ evenSubalgebra (twoSheetSwapAut R A)) :
    twoSheetRelativeFunctional ω x = 0 :=
  odd_functional_eq_zero_on_even (twoSheetSwapAut R A)
    (twoSheetRelativeFunctional ω) (twoSheetRelativeFunctional_isOdd ω) hx

/-- Constructive vanishing of the relative functional on gauge-balanced observables even over
    arbitrary `CommRing R` (no invertibility of `2` required). -/
theorem twoSheetRelativeFunctional_eq_zero_on_even
    {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    (ω : A →ₗ[R] R) {x : A × A} (hx : x ∈ evenSubalgebra (twoSheetSwapAut R A)) :
    twoSheetRelativeFunctional ω x = 0 := by
  have heq : x.1 = x.2 := (mem_evenSubalgebra_twoSheetSwap_iff x).mp hx
  change ω x.1 - ω x.2 = 0
  rw [heq, sub_self]

end TwoSheetWeylFibrationAndSwap

-- ============================================================================
-- SECTION 5: Constructive Functoriality & Product Splitting of GrothendieckGroup
-- ============================================================================

section GrothendieckFunctor

/-- Constructive uniqueness of `GrothendieckGroup.lift` with zero `Classical.choice`
    (avoiding Mathlib's `map_sub` via `sub_eq_add_neg` + `.map_add` + `.map_neg`). -/
theorem grothendieckLift_unique
    {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (g : GrothendieckGroup M →+ G)
    (hg : ∀ m, g (GrothendieckGroup.of m) = f m) :
    g = GrothendieckGroup.lift f := by
  apply AddMonoidHom.ext
  intro x
  refine Quotient.inductionOn x fun p => ?_
  have hp : (Quotient.mk (grothendieckSetoid M) p : GrothendieckGroup M) =
      GrothendieckGroup.of p.1 + (-GrothendieckGroup.of p.2) :=
    Quotient.sound ⟨0, by change p.1 + (0 + p.2) + 0 = (p.1 + 0) + p.2 + 0; abel⟩
  change g (Quotient.mk (grothendieckSetoid M) p) = f p.1 - f p.2
  rw [hp, g.map_add, g.map_neg, hg p.1, hg p.2, sub_eq_add_neg]

/-- Functorial action of `GrothendieckGroup` on any `AddMonoidHom` `f : M →+ N`. -/
def grothendieckMap {M N : Type*} [AddCommMonoid M] [AddCommMonoid N] (f : M →+ N) :
    GrothendieckGroup M →+ GrothendieckGroup N :=
  GrothendieckGroup.lift (GrothendieckGroup.of.comp f)

@[simp] theorem grothendieckMap_of {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (f : M →+ N) (m : M) :
    grothendieckMap f (GrothendieckGroup.of m) = GrothendieckGroup.of (f m) :=
  GrothendieckGroup.lift_of (GrothendieckGroup.of.comp f) m

theorem grothendieckMap_id (M : Type*) [AddCommMonoid M] :
    grothendieckMap (AddMonoidHom.id M) = AddMonoidHom.id (GrothendieckGroup M) := by
  symm
  exact grothendieckLift_unique (GrothendieckGroup.of.comp (AddMonoidHom.id M))
    (AddMonoidHom.id (GrothendieckGroup M)) fun _ => rfl

theorem grothendieckMap_comp
    {M N P : Type*} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P]
    (g : N →+ P) (f : M →+ N) :
    grothendieckMap (g.comp f) = (grothendieckMap g).comp (grothendieckMap f) := by
  symm
  refine grothendieckLift_unique (GrothendieckGroup.of.comp (g.comp f))
    ((grothendieckMap g).comp (grothendieckMap f)) fun m => ?_
  change grothendieckMap g (grothendieckMap f (GrothendieckGroup.of m)) =
    GrothendieckGroup.of (g (f m))
  rw [grothendieckMap_of, grothendieckMap_of]

/-- Evaluation of any lifted group homomorphism on formal differences `mk a b`. -/
@[simp] theorem grothendieckLift_mk
    {M G : Type*} [AddCommMonoid M] [AddCommGroup G]
    (f : M →+ G) (a b : M) :
    GrothendieckGroup.lift f (GrothendieckGroup.mk a b) = f a - f b :=
  rfl

/-- Constructive direct-product splitting `K(M₁ × M₂) ≃+ K(M₁) × K(M₂)` (zero `Classical.choice`). -/
def grothendieckProdEquiv
    (M₁ M₂ : Type*) [AddCommMonoid M₁] [AddCommMonoid M₂] :
    GrothendieckGroup (M₁ × M₂) ≃+ GrothendieckGroup M₁ × GrothendieckGroup M₂ where
  toFun x := (grothendieckMap (AddMonoidHom.fst M₁ M₂) x,
              grothendieckMap (AddMonoidHom.snd M₁ M₂) x)
  invFun p :=
    grothendieckMap (AddMonoidHom.inl M₁ M₂) p.1 +
      grothendieckMap (AddMonoidHom.inr M₁ M₂) p.2
  left_inv x := by
    refine Quotient.inductionOn x fun p => ?_
    have hp : (Quotient.mk (grothendieckSetoid (M₁ × M₂)) p : GrothendieckGroup (M₁ × M₂)) =
        GrothendieckGroup.of p.1 + (-GrothendieckGroup.of p.2) :=
      Quotient.sound ⟨0, by change p.1 + (0 + p.2) + 0 = (p.1 + 0) + p.2 + 0; abel⟩
    change grothendieckMap (AddMonoidHom.inl M₁ M₂)
        (grothendieckMap (AddMonoidHom.fst M₁ M₂) (Quotient.mk _ p)) +
      grothendieckMap (AddMonoidHom.inr M₁ M₂)
        (grothendieckMap (AddMonoidHom.snd M₁ M₂) (Quotient.mk _ p)) =
      (Quotient.mk (grothendieckSetoid (M₁ × M₂)) p : GrothendieckGroup (M₁ × M₂))
    rw [hp]
    simp only [AddMonoidHom.map_add, AddMonoidHom.map_neg, grothendieckMap_of]
    have hsum1 : GrothendieckGroup.of (AddMonoidHom.inl M₁ M₂ (AddMonoidHom.fst M₁ M₂ p.1)) +
        GrothendieckGroup.of (AddMonoidHom.inr M₁ M₂ (AddMonoidHom.snd M₁ M₂ p.1)) =
        GrothendieckGroup.of p.1 := by
      rw [← GrothendieckGroup.of.map_add]
      congr 1
      change (p.1.1 + 0, 0 + p.1.2) = p.1
      rw [add_zero, zero_add]
    have hsum2 : GrothendieckGroup.of (AddMonoidHom.inl M₁ M₂ (AddMonoidHom.fst M₁ M₂ p.2)) +
        GrothendieckGroup.of (AddMonoidHom.inr M₁ M₂ (AddMonoidHom.snd M₁ M₂ p.2)) =
        GrothendieckGroup.of p.2 := by
      rw [← GrothendieckGroup.of.map_add]
      congr 1
      change (p.2.1 + 0, 0 + p.2.2) = p.2
      rw [add_zero, zero_add]
    calc (GrothendieckGroup.of (AddMonoidHom.inl M₁ M₂ (AddMonoidHom.fst M₁ M₂ p.1)) +
            -GrothendieckGroup.of (AddMonoidHom.inl M₁ M₂ (AddMonoidHom.fst M₁ M₂ p.2))) +
          (GrothendieckGroup.of (AddMonoidHom.inr M₁ M₂ (AddMonoidHom.snd M₁ M₂ p.1)) +
            -GrothendieckGroup.of (AddMonoidHom.inr M₁ M₂ (AddMonoidHom.snd M₁ M₂ p.2)))
        = (GrothendieckGroup.of (AddMonoidHom.inl M₁ M₂ (AddMonoidHom.fst M₁ M₂ p.1)) +
            GrothendieckGroup.of (AddMonoidHom.inr M₁ M₂ (AddMonoidHom.snd M₁ M₂ p.1))) +
          -(GrothendieckGroup.of (AddMonoidHom.inl M₁ M₂ (AddMonoidHom.fst M₁ M₂ p.2)) +
            GrothendieckGroup.of (AddMonoidHom.inr M₁ M₂ (AddMonoidHom.snd M₁ M₂ p.2))) := by
            abel
      _ = GrothendieckGroup.of p.1 + (-GrothendieckGroup.of p.2) := by rw [hsum1, hsum2]
  right_inv p := by
    rcases p with ⟨x₁, x₂⟩
    refine Quotient.inductionOn₂ x₁ x₂ fun q₁ q₂ => ?_
    have hq1 : (Quotient.mk (grothendieckSetoid M₁) q₁ : GrothendieckGroup M₁) =
        GrothendieckGroup.of q₁.1 + (-GrothendieckGroup.of q₁.2) :=
      Quotient.sound ⟨0, by change q₁.1 + (0 + q₁.2) + 0 = (q₁.1 + 0) + q₁.2 + 0; abel⟩
    have hq2 : (Quotient.mk (grothendieckSetoid M₂) q₂ : GrothendieckGroup M₂) =
        GrothendieckGroup.of q₂.1 + (-GrothendieckGroup.of q₂.2) :=
      Quotient.sound ⟨0, by change q₂.1 + (0 + q₂.2) + 0 = (q₂.1 + 0) + q₂.2 + 0; abel⟩
    apply Prod.ext
    · change grothendieckMap (AddMonoidHom.fst M₁ M₂)
          (grothendieckMap (AddMonoidHom.inl M₁ M₂) (Quotient.mk _ q₁) +
            grothendieckMap (AddMonoidHom.inr M₁ M₂) (Quotient.mk _ q₂)) =
        (Quotient.mk (grothendieckSetoid M₁) q₁ : GrothendieckGroup M₁)
      rw [hq1, hq2]
      simp only [AddMonoidHom.map_add, AddMonoidHom.map_neg, grothendieckMap_of]
      change (GrothendieckGroup.of q₁.1 + -GrothendieckGroup.of q₁.2) +
          (GrothendieckGroup.of (0 : M₁) + -GrothendieckGroup.of (0 : M₁)) =
        GrothendieckGroup.of q₁.1 + -GrothendieckGroup.of q₁.2
      rw [GrothendieckGroup.of.map_zero, neg_zero, add_zero, add_zero]
    · change grothendieckMap (AddMonoidHom.snd M₁ M₂)
          (grothendieckMap (AddMonoidHom.inl M₁ M₂) (Quotient.mk _ q₁) +
            grothendieckMap (AddMonoidHom.inr M₁ M₂) (Quotient.mk _ q₂)) =
        (Quotient.mk (grothendieckSetoid M₂) q₂ : GrothendieckGroup M₂)
      rw [hq1, hq2]
      simp only [AddMonoidHom.map_add, AddMonoidHom.map_neg, grothendieckMap_of]
      change (GrothendieckGroup.of (0 : M₂) + -GrothendieckGroup.of (0 : M₂)) +
          (GrothendieckGroup.of q₂.1 + -GrothendieckGroup.of q₂.2) =
        GrothendieckGroup.of q₂.1 + -GrothendieckGroup.of q₂.2
      rw [GrothendieckGroup.of.map_zero, neg_zero, add_zero, zero_add]
  map_add' _ _ := by
    apply Prod.ext <;> simp only [AddMonoidHom.map_add] <;> rfl

end GrothendieckFunctor

end InfoGeometry.Canonical.NoncommutativeOperatorInstantiations

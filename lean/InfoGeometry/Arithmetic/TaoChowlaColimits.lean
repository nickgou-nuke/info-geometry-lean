/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/

import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.Limits.Filtered
import Mathlib.CategoryTheory.Limits.Types.Limits
import InfoGeometry.Arithmetic.TaoEntropyFinite
import InfoGeometry.Categorical.FourDimColimitContinuumSynthesis

set_option autoImplicit false

/-!
# Reduced Tao model: inverse limit and cylinder-observable colimit

In Tao's reduced model `g₁=g₂=λ` with common dilation `a`, the scale-`H` finite
state contains the two arrays and the residue modulo the product of primes at
most `H`. Restriction maps make these state spaces an inverse system.
Pullback makes their real-valued observable modules a filtered inductive
system; its colimit is the algebraic space of finite-stage cylinder
observables. The colimit evaluates on compatible inverse-limit threads. These
constructions do not prove the reduction from the general affine target or
the paper's analytic `o(log ω(x))` limit.
-/

noncomputable section

namespace InfoGeometry.Arithmetic.TaoChowlaColimits

open CategoryTheory CategoryTheory.Limits
open InfoGeometry.Arithmetic.TaoEntropyFinite
open InfoGeometry.Categorical.FourDimColimitContinuumSynthesis

/-- Finite state at cutoff `H`: a two-array λ-block and the full primorial
residue. The medium-prime residue in Tao's graph is a further projection of
this ambient residue when `ε²≤1`. -/
abbrev FiniteState (H : ℕ) : Type :=
  (Fin H → Bool × Bool) × Fin (liouvillePrimeModulus H)

/-- Restriction of the block and the primorial residue from cutoff `K` to
cutoff `H`. -/
def stateRestrict {H K : ℕ} (hHK : H ≤ K) :
    FiniteState K → FiniteState H := fun s =>
  (fun j => s.1 (Fin.castLE hHK j), liouvilleResidueReduce s.2)

/-- Restriction maps are identities at equal cutoffs. -/
theorem stateRestrict_refl {H : ℕ} (s : FiniteState H) :
    stateRestrict (Nat.le_refl H) s = s := by
  apply Prod.ext
  · funext j
    simp [stateRestrict]
  · apply Fin.ext
    simp [stateRestrict, liouvilleResidueReduce,
      Nat.mod_eq_of_lt s.2.isLt]

/-- Restriction maps compose across three cutoffs. -/
theorem stateRestrict_comp {H K L : ℕ} (hHK : H ≤ K) (hKL : K ≤ L)
    (s : FiniteState L) :
    stateRestrict hHK (stateRestrict hKL s) =
      stateRestrict (Nat.le_trans hHK hKL) s := by
  apply Prod.ext
  · funext j
    simp [stateRestrict]
  · apply Fin.ext
    simp only [stateRestrict, liouvilleResidueReduce]
    exact Nat.mod_mod_of_dvd _ (liouvillePrimeModulus_dvd H K hHK)

/-- Canonically extend a finite state at cutoff `H` to any larger cutoff
`K`. New block coordinates receive a fixed sign pair, and the smaller
primorial representative is reused as a residue modulo the larger primorial. -/
def stateExtend {H K : ℕ} (hHK : H ≤ K) (target : FiniteState H) :
    FiniteState K := by
  have hmod : liouvillePrimeModulus H ≤ liouvillePrimeModulus K :=
    Nat.le_of_dvd (liouvillePrimeModulus_pos K)
      (liouvillePrimeModulus_dvd H K hHK)
  let block : Fin K → Bool × Bool := fun i =>
    if hi : i.val < H then target.1 ⟨i.val, hi⟩ else (false, false)
  let residue : Fin (liouvillePrimeModulus K) :=
    ⟨target.2.val, lt_of_lt_of_le target.2.isLt hmod⟩
  exact (block, residue)

/-- Restriction recovers the original state after canonical extension. -/
theorem stateRestrict_stateExtend {H K : ℕ} (hHK : H ≤ K)
    (target : FiniteState H) :
    stateRestrict hHK (stateExtend hHK target) = target := by
  have hmod : liouvillePrimeModulus H ≤ liouvillePrimeModulus K :=
    Nat.le_of_dvd (liouvillePrimeModulus_pos K)
      (liouvillePrimeModulus_dvd H K hHK)
  have htarget : target.2.val < liouvillePrimeModulus K :=
    lt_of_lt_of_le target.2.isLt hmod
  apply Prod.ext
  · funext j
    simp [stateRestrict, stateExtend]
  · apply Fin.ext
    simp [stateRestrict, stateExtend, liouvilleResidueReduce,
      Nat.mod_eq_of_lt target.2.isLt]

/-- Canonical extensions are coherent: extending directly to `L` and then
restricting to `K` gives the canonical extension at `K`. -/
theorem stateRestrict_stateExtend_intermediate {H K L : ℕ}
    (hHK : H ≤ K) (hKL : K ≤ L) (target : FiniteState H) :
    stateRestrict hKL (stateExtend (le_trans hHK hKL) target) =
      stateExtend hHK target := by
  apply Prod.ext
  · funext j
    simp [stateRestrict, stateExtend]
  · apply Fin.ext
    have hmod : liouvillePrimeModulus H ≤ liouvillePrimeModulus K :=
      Nat.le_of_dvd (liouvillePrimeModulus_pos K)
        (liouvillePrimeModulus_dvd H K hHK)
    have htarget : target.2.val < liouvillePrimeModulus K :=
      lt_of_lt_of_le target.2.isLt hmod
    simp [stateRestrict, stateExtend, liouvilleResidueReduce,
      Nat.mod_eq_of_lt htarget]

/-- Every finite state at cutoff `H` extends to a state at any larger cutoff.
Thus all transition maps in the inverse system are surjective. -/
theorem stateRestrict_surjective {H K : ℕ} (hHK : H ≤ K) :
    Function.Surjective (stateRestrict hHK) := by
  intro target
  exact ⟨stateExtend hHK target, stateRestrict_stateExtend hHK target⟩

/-- The finite observation of `n` at scale `H`. -/
def observation (a : ℕ+) (H n : ℕ) : FiniteState H :=
  (taoLiouvillePairBlock a H n, liouvillePrimeResidue H n)

/-- Restricting the two-array block recovers the block observed directly at
the smaller cutoff. -/
theorem pairBlock_restrict_observation (a : ℕ+) (H K n : ℕ)
    (hHK : H ≤ K) :
    (fun j : Fin H => taoLiouvillePairBlock a K n (Fin.castLE hHK j)) =
      taoLiouvillePairBlock a H n := by
  funext j
  simp [taoLiouvillePairBlock]

/-- The finite observations are compatible with all state restrictions. -/
theorem observation_compatible (a : ℕ+) (H K n : ℕ)
    (hHK : H ≤ K) :
    stateRestrict hHK (observation a K n) = observation a H n := by
  apply Prod.ext
  · exact pairBlock_restrict_observation a H K n hHK
  · exact liouvilleResidueReduce_observation_eq H K n hHK

/-- When `ε²≤1`, Tao's medium-prime band is contained in the ambient set of
all primes at most `H`. -/
theorem taoMediumPrimes_subset (epsilon : ℝ) (H : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1) :
    taoMediumPrimes epsilon H ⊆ liouvillePrimesUpTo H := by
  intro p hp
  rcases Finset.mem_filter.mp hp with ⟨_, ⟨hpPrime, _⟩⟩
  have hpBounds := mem_taoMediumPrimes_bounds epsilon H p hp
  have hpUpper : (p : ℝ) ≤ (H : ℝ) :=
    le_trans hpBounds.2
      (by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hepsilon (Nat.cast_nonneg H))
  have hpNat : p ≤ H := by exact_mod_cast hpUpper
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), hpPrime⟩

/-- The product modulus of Tao's medium-prime band divides the ambient
primorial modulus. -/
theorem taoMediumPrimeModulus_dvd_ambient (epsilon : ℝ) (H : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1) :
    taoMediumPrimeModulus epsilon H ∣ liouvillePrimeModulus H := by
  unfold taoMediumPrimeModulus liouvillePrimeModulus
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (taoMediumPrimes_subset epsilon H hepsilon)

/-- Project the ambient primorial residue to Tao's medium-prime residue. -/
def mediumResidueProjection (epsilon : ℝ) (H : ℕ) :
    Fin (liouvillePrimeModulus H) → Fin (taoMediumPrimeModulus epsilon H) :=
  fun r => ⟨r.val % taoMediumPrimeModulus epsilon H,
    Nat.mod_lt _ (taoMediumPrimeModulus_pos epsilon H)⟩

/-- The ambient residue projection agrees with Tao's direct medium-prime
residue observation on every integer sample. -/
theorem mediumResidueProjection_observation (epsilon : ℝ) (H n : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1) :
    mediumResidueProjection epsilon H (liouvillePrimeResidue H n) =
      taoMediumPrimeResidue epsilon H n := by
  apply Fin.ext
  simp only [mediumResidueProjection, liouvillePrimeResidue,
    taoMediumPrimeResidue]
  exact Nat.mod_mod_of_dvd n
    (taoMediumPrimeModulus_dvd_ambient epsilon H hepsilon)

/-- Project a finite ambient state to the reduced-model sign block and
medium-prime residue. The sign block is the `g₁=g₂=λ` specialization, not the
paper's general discretized complex block. -/
def taoPaperStateProjection (epsilon : ℝ) (H : ℕ) :
    FiniteState H →
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) :=
  fun s => (s.1, mediumResidueProjection epsilon H s.2)

/-- The projection of the ambient observation is exactly the reduced-model
sign pair-block and medium-prime observation. -/
theorem taoPaperStateProjection_observation
    (a : ℕ+) (epsilon : ℝ) (H n : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1) :
    taoPaperStateProjection epsilon H (observation a H n) =
      (taoLiouvillePairBlock a H n, taoMediumPrimeResidue epsilon H n) := by
  apply Prod.ext
  · rfl
  · exact mediumResidueProjection_observation epsilon H n hepsilon

/-- Finite logarithmic law on the nested ambient state carrying all primes
at most `H`. -/
def ambientJointDistribution (x : ℝ) (omega : ℝ → ℝ)
    (a : ℕ+) (H : ℕ) : FiniteState H → ℝ :=
  weightedDistribution
    (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow x omega)
    (observation a H) (taoLogWindowWeight x omega)

/-- Expectations under the ambient law are exactly the logarithmic-window
averages of finite observations. -/
theorem ambientJoint_expectation_eq
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H : ℕ)
    (observable : FiniteState H → ℝ) :
    (∑ s, ambientJointDistribution x omega a H s * observable s) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n * observable (observation a H n) := by
  rw [ambientJointDistribution, weightedDistribution_expectation_eq]

/-- The reduced-model sign-block/medium-prime law is the pushforward of the
ambient nested finite law under the medium-prime residue projection. -/
theorem ambientLaw_pushforward_to_tao
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (epsilon : ℝ) (H : ℕ)
    (hepsilon : epsilon ^ 2 ≤ 1)
    (target :
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H)) :
    weightedDistribution Finset.univ (taoPaperStateProjection epsilon H)
      (ambientJointDistribution x omega a H) target =
      taoLiouvillePairJointDistribution x omega a epsilon H target := by
  let delta := fun s :
      (Fin H → Bool × Bool) × Fin (taoMediumPrimeModulus epsilon H) =>
    if s = target then (1 : ℝ) else 0
  have hpush := weightedDistribution_expectation_eq
    (Finset.univ : Finset (FiniteState H))
    (taoPaperStateProjection epsilon H)
    (ambientJointDistribution x omega a H) delta
  have hcollapse :
      (∑ s, weightedDistribution Finset.univ
          (taoPaperStateProjection epsilon H)
          (ambientJointDistribution x omega a H) s * delta s) =
        weightedDistribution Finset.univ (taoPaperStateProjection epsilon H)
          (ambientJointDistribution x omega a H) target := by
    simp [delta]
  rw [hcollapse] at hpush
  have hamb := ambientJoint_expectation_eq x omega a H
    (fun s => delta (taoPaperStateProjection epsilon H s))
  have hpaper := taoLiouvillePairJoint_expectation_eq x omega a epsilon H delta
  have hsample :
      (∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega,
        taoLogWindowWeight x omega n *
          delta (taoPaperStateProjection epsilon H (observation a H n))) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
        x omega,
        taoLogWindowWeight x omega n *
          delta (taoLiouvillePairBlock a H n,
            taoMediumPrimeResidue epsilon H n) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [taoPaperStateProjection_observation a epsilon H n hepsilon]
  calc
    weightedDistribution Finset.univ (taoPaperStateProjection epsilon H)
        (ambientJointDistribution x omega a H) target =
      ∑ s, ambientJointDistribution x omega a H s *
        delta (taoPaperStateProjection epsilon H s) := hpush
    _ = ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          delta (taoPaperStateProjection epsilon H (observation a H n)) := hamb
    _ = ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          delta (taoLiouvillePairBlock a H n,
            taoMediumPrimeResidue epsilon H n) := hsample
    _ = ∑ s, taoLiouvillePairJointDistribution x omega a epsilon H s * delta s :=
      hpaper.symm
    _ = taoLiouvillePairJointDistribution x omega a epsilon H target := by
      simp [delta]

/-- The inverse limit of Tao's nested finite state spaces, using the existing
repo-owned compatible-thread carrier and its universal cone API. -/
abbrev StateInverseLimit : Type :=
  ConcreteProjectiveLimit FiniteState
    (fun _H _K hHK => stateRestrict hHK)

/-- Extend any state at a finite cutoff to a compatible thread of all
cutoffs. Below the chosen cutoff use restriction; above it use the coherent
canonical finite extensions. -/
def stateThreadExtension (H : ℕ) (target : FiniteState H) :
    StateInverseLimit := by
  refine ⟨fun K => if h : H ≤ K then stateExtend h target
    else stateRestrict (le_of_not_ge h) target, ?_⟩
  intro m n hmn
  by_cases hm : H ≤ m
  · have hn : H ≤ n := le_trans hm hmn
    simp only [dif_pos hm, dif_pos hn]
    exact stateRestrict_stateExtend_intermediate hm hmn target
  · by_cases hn : H ≤ n
    · have hmH : m ≤ H := by omega
      simp only [dif_neg hm, dif_pos hn]
      calc
        stateRestrict hmn (stateExtend hn target) =
            stateRestrict hmH (stateRestrict hn (stateExtend hn target)) := by
          rw [← stateRestrict_comp hmH hn (stateExtend hn target)]
        _ = stateRestrict hmH target := by
          rw [stateRestrict_stateExtend hn target]
    · have hnH : n ≤ H := by omega
      simp only [dif_neg hm, dif_neg hn]
      exact stateRestrict_comp hmn hnH target

/-- Every finite-state projection from the compatible-thread inverse limit is
surjective; a prescribed finite state has the explicit extension above. -/
theorem stateInverseLimit_projection_surjective (H : ℕ) :
    Function.Surjective
      (ConcreteProjectiveLimit.proj FiniteState
        (fun _H _K hHK => stateRestrict hHK) H) := by
  intro target
  refine ⟨stateThreadExtension H target, ?_⟩
  change (if h : H ≤ H then stateExtend h target
    else stateRestrict (le_of_not_ge h) target) = target
  rw [dif_pos (le_refl H)]
  apply Prod.ext
  · funext i
    simp [stateExtend]
  · apply Fin.ext
    rfl

/-- The native contravariant `Type` diagram associated with Tao's finite-state
restrictions. Its arrows are the actual restriction maps, with identity and
composition laws inherited from `stateRestrict_refl` and
`stateRestrict_comp`. -/
def stateInverseSystem : ℕᵒᵖ ⥤ Type :=
  inverseSystemFunctor FiniteState
    (fun _H _K hHK => stateRestrict hHK)
    (by
      intro H s
      exact stateRestrict_refl s)
    (by
      intro H K L hHK hKL s
      exact stateRestrict_comp hHK hKL s)

/-- The categorical inverse limit of Tao's finite state diagram in `Type`. -/
local notation "NativeStateInverseLimit" => limit stateInverseSystem

/-- The compatible-thread carrier already used in this file is equivalent to
the native categorical limit of the state diagram. This bridge preserves the
finite-stage projections and upgrades the inverse-limit universal property to
Mathlib's `IsLimit`. -/
noncomputable def stateInverseThreadEquivNative :
    StateInverseLimit ≃ NativeStateInverseLimit :=
  (ConcreteProjectiveLimit.equivOppositeSections FiniteState
    (fun _H _K hHK => stateRestrict hHK)
    (by
      intro H s
      exact stateRestrict_refl s)
    (by
      intro H K L hHK hKL s
      exact stateRestrict_comp hHK hKL s)).trans
    (Types.limitEquivSections stateInverseSystem).symm

/-- Mathlib's chosen cone on the state diagram is limiting. -/
noncomputable def stateInverseSystem_isLimit : IsLimit (limit.cone stateInverseSystem) :=
  limit.isLimit stateInverseSystem

/-- Every integer sample determines a compatible thread of all finite
observations. -/
def observationThread (a : ℕ+) (n : ℕ) : StateInverseLimit :=
  ⟨fun H => observation a H n,
    fun H K hHK => observation_compatible a H K n hHK⟩

/-- The inverse-limit projection of an integer sample is its finite
observation at every cutoff. -/
@[simp]
theorem observationThread_proj (a : ℕ+) (n H : ℕ) :
    ConcreteProjectiveLimit.proj FiniteState
      (fun _H _K hHK => stateRestrict hHK) H (observationThread a n) =
      observation a H n := rfl

/-- The native categorical projection agrees with the compatible-thread
projection under `stateInverseThreadEquivNative`. -/
@[simp]
theorem stateInverseThreadEquivNative_proj (thread : StateInverseLimit)
    (H : ℕ) :
    limit.π stateInverseSystem (Opposite.op H)
        (stateInverseThreadEquivNative thread) =
      ConcreteProjectiveLimit.proj FiniteState
        (fun _H _K hHK => stateRestrict hHK) H thread := by
  let sec : stateInverseSystem.sections :=
    (ConcreteProjectiveLimit.equivOppositeSections FiniteState
      (fun _H _K hHK => stateRestrict hHK)
      (fun H s => stateRestrict_refl s)
      (fun hHK hKL s => stateRestrict_comp hHK hKL s) thread)
  change limit.π stateInverseSystem (Opposite.op H)
      ((Types.limitEquivSections stateInverseSystem).symm sec) =
    ConcreteProjectiveLimit.proj FiniteState
      (fun _H _K hHK => stateRestrict hHK) H thread
  rw [Types.limitEquivSections_symm_apply stateInverseSystem sec]
  rfl

/-- Every categorical inverse-limit projection onto a finite state is
surjective, transported from the explicit compatible-thread extension. -/
theorem nativeStateInverseLimit_projection_surjective (H : ℕ) :
    Function.Surjective (limit.π stateInverseSystem (Opposite.op H)) := by
  intro target
  obtain ⟨thread, hthread⟩ := stateInverseLimit_projection_surjective H target
  refine ⟨stateInverseThreadEquivNative thread, ?_⟩
  rw [stateInverseThreadEquivNative_proj]
  exact hthread

/-- Every integer sample, viewed in the native categorical inverse limit. -/
def observationThreadNative (a : ℕ+) (n : ℕ) : NativeStateInverseLimit :=
  stateInverseThreadEquivNative (observationThread a n)

/-- Native categorical projections of an integer sample recover its finite
observation. -/
@[simp]
theorem observationThreadNative_proj (a : ℕ+) (n H : ℕ) :
    limit.π stateInverseSystem (Opposite.op H) (observationThreadNative a n) =
      observation a H n := by
  dsimp only [observationThreadNative]
  rw [stateInverseThreadEquivNative_proj, observationThread_proj]

/-- Real-valued observables at a finite cutoff. -/
local notation "Observable" H:arg => FiniteState H → ℝ

/-- Pullback of an observable along any finite-state restriction map. -/
def observableRestrict {H K : ℕ} (hHK : H ≤ K) :
    Observable H →ₗ[ℝ] Observable K where
  toFun f s := f (stateRestrict hHK s)
  map_add' f g := by
    funext s
    rfl
  map_smul' c f := by
    funext s
    rfl

/-- Pullback of finite observables is injective because every smaller state
has a compatible extension at the larger finite cutoff. -/
theorem observableRestrict_injective {H K : ℕ} (hHK : H ≤ K) :
    Function.Injective (observableRestrict hHK) := by
  intro f g hfg
  funext s
  obtain ⟨t, ht⟩ := stateRestrict_surjective hHK s
  have heval := congrFun hfg t
  change f (stateRestrict hHK t) = g (stateRestrict hHK t) at heval
  rw [ht] at heval
  exact heval

/-- Pullback of an observable along the one-step state restriction. -/
def observablePullback (H : ℕ) :
    Observable H →ₗ[ℝ] Observable (H + 1) :=
  observableRestrict (Nat.le_succ H)

/-- The finite observable modules form a functor under pullback along the
state restriction maps. -/
def observableStageDiagram : ℕ ⥤ ModuleCat ℝ where
  obj H := ModuleCat.of ℝ (Observable H)
  map {H K} f := ModuleCat.ofHom (observableRestrict (leOfHom f))
  map_id H := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro observable
    funext state
    simp [observableRestrict, stateRestrict_refl]
  map_comp {H K L} f g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro observable
    funext state
    simp [observableRestrict, stateRestrict_comp]

/-- The diagram's successor map is the expected one-step pullback. -/
@[simp]
theorem observableStageDiagram_map_succ (H : ℕ) :
    observableStageDiagram.map (homOfLE (Nat.le_succ H)) =
      ModuleCat.ofHom (observablePullback H) := rfl

/-- Filtered inductive colimit of the finite cylinder-observable modules. -/
abbrev ObservableFilteredColimit : ModuleCat ℝ := colimit observableStageDiagram

/-- Expectation of a finite cylinder observable under the ambient Tao law at
cutoff `H`. -/
def ambientExpectation (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H : ℕ) :
    Observable H →ₗ[ℝ] ℝ where
  toFun observable :=
    ∑ state, ambientJointDistribution x omega a H state * observable state
  map_add' f g := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul]
    calc
      ∑ state, ambientJointDistribution x omega a H state * (c * f state) =
          ∑ state, c * (ambientJointDistribution x omega a H state * f state) := by
        refine Finset.sum_congr rfl fun state _ => by ring
      _ = c * ∑ state, ambientJointDistribution x omega a H state * f state :=
        (Finset.mul_sum _ _ _).symm

/-- Positivity of the finite expectation functional on nonnegative
observables, whenever Tao's logarithmic window is nonempty. -/
theorem ambientExpectation_nonneg
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty)
    (observable : Observable H) (hobservable : ∀ state, 0 ≤ observable state) :
    0 ≤ ambientExpectation x omega a H observable := by
  change 0 ≤ ∑ s, ambientJointDistribution x omega a H s * observable s
  rw [ambientJoint_expectation_eq]
  apply Finset.sum_nonneg
  intro n hn
  have hnpos := (Finset.mem_filter.mp hn).2.1
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hnpos
  have hweight : 0 ≤ taoLogWindowWeight x omega n := by
    unfold taoLogWindowWeight
    exact div_nonneg (one_div_nonneg.mpr hnreal.le)
      (taoLogWindowMass_pos x omega hwindow).le
  exact mul_nonneg hweight (hobservable (observation a H n))

/-- The finite expectation functional preserves the constant-one observable. -/
theorem ambientExpectation_one
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H : ℕ)
    (hwindow : (InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
      x omega).Nonempty) :
    ambientExpectation x omega a H (fun _ => (1 : ℝ)) = 1 := by
  change (∑ s, ambientJointDistribution x omega a H s * (1 : ℝ)) = 1
  simp only [mul_one]
  unfold ambientJointDistribution
  rw [weightedDistribution_sum_eq_sum_weights]
  exact taoLogWindowWeight_sum_eq_one x omega hwindow

/-- The finite ambient expectations are compatible under pullback along
state restriction. Thus they form a cocone on the observable diagram. -/
def ambientExpectationCocone (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) :
    Cocone observableStageDiagram where
  pt := ModuleCat.of ℝ ℝ
  ι := {
    app := fun H => ModuleCat.ofHom (ambientExpectation x omega a H)
    naturality := by
      intro H K f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro (observable : Observable H)
      change (∑ s, ambientJointDistribution x omega a K s *
          observable (stateRestrict (leOfHom f) s)) =
        ∑ s, ambientJointDistribution x omega a H s * observable s
      rw [ambientJoint_expectation_eq, ambientJoint_expectation_eq]
      apply Finset.sum_congr rfl
      intro n hn
      rw [observation_compatible a H K n (leOfHom f)]
  }

/-- The compatible finite expectations descend through the filtered colimit
to a single linear functional on all cylinder observables. -/
def ambientExpectationOnColimit (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) :
    ObservableFilteredColimit ⟶ ModuleCat.of ℝ ℝ :=
  colimit.desc observableStageDiagram (ambientExpectationCocone x omega a)

/-- Canonical map of scale-`H` observables into the filtered colimit. -/
def observableColimitInjection (H : ℕ) :
    observableStageDiagram.obj H ⟶ colimit observableStageDiagram :=
  colimit.ι observableStageDiagram H

/-- Readback of the colimit expectation at each finite cutoff. -/
@[reassoc]
theorem ambientExpectationOnColimit_stage
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H : ℕ) :
    observableColimitInjection H ≫ ambientExpectationOnColimit x omega a =
      ModuleCat.ofHom (ambientExpectation x omega a H) :=
  colimit.ι_desc (ambientExpectationCocone x omega a) H

/-- The stage injections identify an observable with its pullback at the next
scale inside the filtered colimit. -/
@[reassoc]
theorem observableColimitInjection_succ (H : ℕ) :
    observableStageDiagram.map (homOfLE (Nat.le_succ H)) ≫
        observableColimitInjection (H + 1) =
      observableColimitInjection H := by
  exact colimit.w observableStageDiagram (homOfLE (Nat.le_succ H))

/-- Every transition map in the observable diagram is injective: restriction
of states is surjective, so pullback cannot identify distinct observables. -/
theorem observableStageDiagram_map_injective {H K : ℕ} (f : H ⟶ K) :
    Function.Injective (observableStageDiagram.map f).hom := by
  change Function.Injective (observableRestrict (leOfHom f))
  exact observableRestrict_injective (leOfHom f)

/-- The finite-stage observables embed into the filtered colimit. Thus the
algebraic colimit does not collapse distinctions already visible at a finite
cutoff. -/
theorem observableColimitInjection_injective (H : ℕ) :
    Function.Injective (observableColimitInjection H).hom := by
  have hmaps : ∀ (i j : ℕ) (f : i ⟶ j),
      Mono (observableStageDiagram.map f) := by
    intro i j f
    rw [ModuleCat.mono_iff_injective]
    exact observableStageDiagram_map_injective f
  letI : ∀ (i j : ℕ) (f : i ⟶ j),
      Mono (observableStageDiagram.map f) := hmaps
  have hmono : Mono (observableColimitInjection H) :=
    (colimit.isColimit observableStageDiagram).mono_ι_app_of_isFiltered H
  exact (ModuleCat.mono_iff_injective _).mp hmono

private noncomputable def observableColimitExplicitIso :
    ObservableFilteredColimit ≅
      (ModuleCat.FilteredColimits.colimitCocone observableStageDiagram).pt :=
  (colimit.isColimit observableStageDiagram).coconePointUniqueUpToIso
    (ModuleCat.FilteredColimits.colimitCoconeIsColimit observableStageDiagram)

/-- Every element of the native categorical observable colimit is represented
by an observable from one finite cutoff. -/
theorem observableColimit_exists_stage_rep (x : ObservableFilteredColimit) :
    ∃ (H : ℕ) (f : Observable H),
      x = (observableColimitInjection H).hom f := by
  let y := observableColimitExplicitIso.hom x
  obtain ⟨H, f, hf⟩ :=
    ModuleCat.FilteredColimits.M.mk_surjective observableStageDiagram y
  refine ⟨H, f, ?_⟩
  have h_id : observableColimitExplicitIso.hom ≫
      observableColimitExplicitIso.inv = 𝟙 _ :=
    observableColimitExplicitIso.hom_inv_id
  have hx : x = observableColimitExplicitIso.inv y :=
    (congrArg (fun F => F.hom x) h_id).symm
  have h_mk :
      ModuleCat.FilteredColimits.M.mk observableStageDiagram ⟨H, f⟩ =
        ((ModuleCat.FilteredColimits.colimitCocone
          observableStageDiagram).ι.app H).hom f := rfl
  have h_fac :=
    (ModuleCat.FilteredColimits.colimitCoconeIsColimit
      observableStageDiagram).fac
      (colimit.cocone observableStageDiagram) H
  have h_fac' :
      (ModuleCat.FilteredColimits.colimitCocone
        observableStageDiagram).ι.app H ≫ observableColimitExplicitIso.inv =
          colimit.ι observableStageDiagram H := h_fac
  have h_eval := congrArg (fun F => F.hom f) h_fac'
  rw [hx, ← hf, h_mk]
  exact h_eval

/-- Universal descent of compatible linear functionals on all finite stages
to the filtered observable colimit. -/
def descendObservableCocone
    (c : Cocone observableStageDiagram) :
    colimit observableStageDiagram ⟶ c.pt :=
  colimit.desc observableStageDiagram c

/-- Readback of a descended functional on every finite cylinder stage. -/
@[reassoc]
theorem descendObservableCocone_stage
    (c : Cocone observableStageDiagram) (H : ℕ) :
    observableColimitInjection H ≫ descendObservableCocone c = c.ι.app H :=
  colimit.ι_desc c H

/-- Evaluate a finite cylinder observable on a compatible infinite state
thread by projecting the thread to the given cutoff. -/
def threadObservableEvaluation (H : ℕ) :
    Observable H →ₗ[ℝ] StateInverseLimit → ℝ where
  toFun f thread :=
    f (ConcreteProjectiveLimit.proj FiniteState
      (fun _H _K hHK => stateRestrict hHK) H thread)
  map_add' f g := by
    funext thread
    rfl
  map_smul' c f := by
    funext thread
    rfl

/-- Evaluation at a finite cutoff is injective because every finite state is
the projection of a compatible inverse-limit thread. -/
theorem threadObservableEvaluation_injective (H : ℕ) :
    Function.Injective (threadObservableEvaluation H) := by
  intro f g hfg
  funext s
  obtain ⟨thread, hthread⟩ := stateInverseLimit_projection_surjective H s
  have heval := congrFun hfg thread
  change f (ConcreteProjectiveLimit.proj FiniteState
      (fun _H _K hHK => stateRestrict hHK) H thread) =
    g (ConcreteProjectiveLimit.proj FiniteState
      (fun _H _K hHK => stateRestrict hHK) H thread) at heval
  rw [hthread] at heval
  exact heval

/-- The finite cylinder evaluations form a cocone over the observable
diagram, because every inverse-limit thread has compatible projections. -/
def threadObservableCocone : Cocone observableStageDiagram where
  pt := ModuleCat.of ℝ (StateInverseLimit → ℝ)
  ι := {
    app := fun H => ModuleCat.ofHom (threadObservableEvaluation H)
    naturality := by
      intro H K f
      apply ModuleCat.hom_ext
      ext observable
      funext thread
      change observable (stateRestrict (leOfHom f)
        (ConcreteProjectiveLimit.proj FiniteState
          (fun _H _K hHK => stateRestrict hHK) K thread)) =
        observable (ConcreteProjectiveLimit.proj FiniteState
          (fun _H _K hHK => stateRestrict hHK) H thread)
      exact congrArg observable
        (ConcreteProjectiveLimit.proj_compatible FiniteState
          (fun _H _K hHK => stateRestrict hHK) (leOfHom f) thread)
  }

/-- The colimit of finite cylinder observables acts on compatible infinite
state threads. This is the canonical map from the filtered inductive colimit
to functions on the inverse limit. -/
def evaluateObservableColimit :
    ObservableFilteredColimit ⟶ ModuleCat.of ℝ (StateInverseLimit → ℝ) :=
  colimit.desc observableStageDiagram threadObservableCocone

/-- On each finite stage, evaluation of the colimit map is ordinary
projection to that stage followed by the finite observable. -/
@[reassoc]
theorem evaluateObservableColimit_stage (H : ℕ) :
    observableColimitInjection H ≫ evaluateObservableColimit =
      ModuleCat.ofHom (threadObservableEvaluation H) :=
  colimit.ι_desc threadObservableCocone H

/-- The native filtered colimit of finite observables embeds into all
real-valued functions on compatible inverse-limit threads. The proof reduces
an arbitrary colimit element to a finite-stage representative, then uses
surjectivity of that stage's inverse-limit projection. -/
theorem evaluateObservableColimit_injective :
    Function.Injective evaluateObservableColimit.hom := by
  intro x y hxy
  have hzero : evaluateObservableColimit.hom (x - y) = 0 := by
    rw [map_sub, hxy, sub_self]
  obtain ⟨H, f, hrep⟩ := observableColimit_exists_stage_rep (x - y)
  have hstage : threadObservableEvaluation H f = 0 := by
    rw [hrep] at hzero
    change (observableColimitInjection H ≫ evaluateObservableColimit).hom f = 0 at hzero
    rw [evaluateObservableColimit_stage H] at hzero
    exact hzero
  have hfzero : f = 0 := by
    apply threadObservableEvaluation_injective H
    exact hstage
  have hsub : x - y = 0 := by
    rw [hrep, hfzero]
    exact map_zero _
  exact sub_eq_zero.mp hsub

/-- Transport functions on compatible state threads to functions on the
native categorical inverse limit. -/
def compatibleThreadFunctionTransport :
    (StateInverseLimit → ℝ) →ₗ[ℝ] (NativeStateInverseLimit → ℝ) where
  toFun f native := f ((stateInverseThreadEquivNative).symm native)
  map_add' f g := rfl
  map_smul' c f := rfl

/-- Evaluate a finite cylinder observable by the projection from the native
categorical inverse limit. -/
def nativeThreadObservableEvaluation (H : ℕ) :
    Observable H →ₗ[ℝ] NativeStateInverseLimit → ℝ where
  toFun f thread :=
    f (limit.π stateInverseSystem (Opposite.op H) thread)
  map_add' f g := by
    funext thread
    rfl
  map_smul' c f := by
    funext thread
    rfl

/-- A finite observable is determined by its values on the native
categorical inverse limit, since every finite-stage projection is surjective. -/
theorem nativeThreadObservableEvaluation_injective (H : ℕ) :
    Function.Injective (nativeThreadObservableEvaluation H) := by
  intro f g hfg
  funext state
  obtain ⟨thread', hthread'⟩ :=
    nativeStateInverseLimit_projection_surjective H state
  have heval := congrFun hfg thread'
  change f (limit.π stateInverseSystem (Opposite.op H) thread') =
      g (limit.π stateInverseSystem (Opposite.op H) thread') at heval
  rw [hthread'] at heval
  exact heval

/-- The cylinder-observable colimit evaluated on the native categorical
inverse limit of finite states. This is the colimit map transported across
the proven compatible-thread/native-limit equivalence. -/
def evaluateObservableColimitNative :
    ObservableFilteredColimit ⟶
      ModuleCat.of ℝ (NativeStateInverseLimit → ℝ) :=
  evaluateObservableColimit ≫
    ModuleCat.ofHom compatibleThreadFunctionTransport

/-- Transport across the native-limit equivalence preserves distinction
between functions on compatible threads. -/
theorem compatibleThreadFunctionTransport_injective :
    Function.Injective compatibleThreadFunctionTransport := by
  intro f g hfg
  funext thread
  have heval := congrFun hfg (stateInverseThreadEquivNative thread)
  simpa [compatibleThreadFunctionTransport] using heval

/-- The native categorical inverse-limit readout of the observable colimit
is injective as well. -/
theorem evaluateObservableColimitNative_injective :
    Function.Injective evaluateObservableColimitNative.hom := by
  intro x y hxy
  apply evaluateObservableColimit_injective
  apply compatibleThreadFunctionTransport_injective
  change compatibleThreadFunctionTransport
      (evaluateObservableColimit.hom x) =
    compatibleThreadFunctionTransport (evaluateObservableColimit.hom y) at hxy
  exact hxy

/-- Stage readback of the cylinder-observable colimit on the native inverse
limit; the value is the observable applied to the categorical limit
projection. -/
@[reassoc]
theorem evaluateObservableColimitNative_stage (H : ℕ) :
    observableColimitInjection H ≫ evaluateObservableColimitNative =
      ModuleCat.ofHom (nativeThreadObservableEvaluation H) := by
  rw [evaluateObservableColimitNative, ← Category.assoc,
    evaluateObservableColimit_stage]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro observable
  funext native
  change observable (ConcreteProjectiveLimit.proj FiniteState
      (fun _H _K hHK => stateRestrict hHK) H
      ((stateInverseThreadEquivNative).symm native)) =
    observable (limit.π stateInverseSystem (Opposite.op H) native)
  have hproj := stateInverseThreadEquivNative_proj
    ((stateInverseThreadEquivNative).symm native) H
  simpa using congrArg observable hproj.symm

/-- Evaluating a finite observable on an integer's inverse-limit thread
recovers its directly observed finite state. -/
@[simp]
theorem threadObservableEvaluation_observationThread
    (a : ℕ+) (n H : ℕ) (observable : Observable H) :
    threadObservableEvaluation H observable (observationThread a n) =
      observable (observation a H n) := rfl

/-- The colimit expectation on a finite cylinder is exactly the logarithmic
average of that cylinder evaluated on the corresponding inverse-limit
observation threads. This connects the finite Tao laws, the filtered
inductive colimit, and the projective thread carrier without asserting a
measure extension to the entire inverse limit. -/
theorem ambientExpectationOnColimit_eq_observationThread_average
    (x : ℝ) (omega : ℝ → ℝ) (a : ℕ+) (H : ℕ)
    (observable : Observable H) :
    (ambientExpectationOnColimit x omega a).hom
        ((observableColimitInjection H).hom observable) =
      ∑ n ∈ InfoGeometry.Arithmetic.TaoChowlaFiniteStage.logarithmicWindow
          x omega,
        taoLogWindowWeight x omega n *
          threadObservableEvaluation H observable (observationThread a n) := by
  change (observableColimitInjection H ≫
      ambientExpectationOnColimit x omega a).hom observable = _
  rw [ambientExpectationOnColimit_stage]
  change ambientExpectation x omega a H observable = _
  change (∑ s, ambientJointDistribution x omega a H s * observable s) = _
  rw [ambientJoint_expectation_eq]
  apply Finset.sum_congr rfl
  intro n hn
  rw [threadObservableEvaluation_observationThread]

end InfoGeometry.Arithmetic.TaoChowlaColimits

end

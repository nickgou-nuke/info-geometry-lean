/-
Copyright (c) 2026 InfoGeometry Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: InfoGeometry Engine Contributors
-/
import InfoGeometry.Twistor.ProjectiveNullConfigurationCovering
import InfoGeometry.Algebra.FiniteSpinAlgebra
import InfoGeometry.Twistor.ProjectiveNullConfigurationFiberEquiv
import InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
import InfoGeometry.Canonical.ProjectiveFoundation
import InfoGeometry.Topology.TwistedKTheoryAndOrientifolds
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup

/-!
# Deck-permutation monodromy of projective-null configurations

The finite permutation quotient of ordered projective-null configurations is
already known to be a covering under explicit local compactness and Hausdorff
hypotheses.  This owner applies Mathlib's homotopy-invariant covering
monodromy to a based loop class and reads the lifted endpoint as the unique
permutation of the chosen ordered base configuration.

This is genuine covering-space deck monodromy.  It does not identify the
fundamental group with an Artin or spherical braid group, select elementary
exchange loops, construct conformal-block monodromy, or assert an anyon
interpretation.

## Projective Null-Configuration Counting vs `ZMod 2` / `ℂˣ` Exchange Sign

In the projective geometry of counting (`ℂℙ¹` / `TwistorSpace Q ⊂ ℙ K V`),
individual null configuration points are equivalence classes modulo `Kˣ`
(or `ℂˣ`) scaling, so a projective representation `ρ` preserving `Q` up to a
unit scalar acts genuinely on `TwistorSpace Q` and `NullOrderedConfiguration Q n`
with its `Kˣ` 2-cocycle defect absorbed in the quotient. By contrast, passing
from ordered to unordered configurations remembers the permutation parity of
based loops: `unorderedConfigurationSignDoubleCover` and
`unorderedConfigurationExchangeSignHom` place the exchange monodromy sign in
the `ZMod 2` `DoubleCover` / `{±1} ⊂ ℂˣ` fiber.

**Finite-dimensional scope boundary:** This module formalizes finite
configurations of projective-null rays and discrete finite-group (`Equiv.Perm (Fin n)`,
`ZMod 2`, `{±1} ⊂ ℂˣ`) covering monodromy; infinite-dimensional Fredholm
determinants and analytic `ζ`-regularized holonomies remain outside this scope.
-/

open scoped LinearAlgebra.Projectivization

noncomputable section

namespace InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy

open InfoGeometry.Twistor.ProjectiveNullConfiguration
open InfoGeometry.Twistor.ProjectiveNullConfigurationCovering
open InfoGeometry.Twistor.ProjectiveNullConfigurationFiberEquiv
open InfoGeometry.Twistor.ProjectiveNullConfigurationTopology
open InfoGeometry.Twistor.ProjectiveNullUnorderedConfiguration

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-! ## Generic covering-monodromy calculus -/

/-- Covering monodromy respects path concatenation: lifting the concatenated
class is the same as lifting the first class and then lifting the second from
the resulting point. -/
theorem coveringMonodromy_trans_apply
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) {x y z : X}
    (gamma : Path.Homotopic.Quotient x y)
    (delta : Path.Homotopic.Quotient y z)
    (e : {q : E // f q = x}) :
    cov.monodromy (gamma.trans delta) e =
      cov.monodromy delta (cov.monodromy gamma e) := by
  refine Quotient.inductionOn gamma ?_
  intro gamma
  refine Quotient.inductionOn delta ?_
  intro delta
  apply Subtype.ext
  change (cov.liftPath (↑(gamma.trans delta)) e _) 1 = _
  rw [cov.liftPath_trans e.property.symm gamma delta]
  simp only [IsCoveringMap.monodromy, Quotient.lift_mk]
  simp

/-- A based loop class acts invertibly on the fiber of a covering map. -/
noncomputable def coveringMonodromyEquiv
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) {x : X}
    (gamma : FundamentalGroup X x) :
    {q : E // f q = x} ≃ {q : E // f q = x} where
  toFun := cov.monodromy gamma.asHom
  invFun := cov.monodromy gamma.asHom.symm
  left_inv e := by
    rw [← coveringMonodromy_trans_apply cov gamma.asHom gamma.asHom.symm e,
      Path.Homotopic.Quotient.trans_symm, cov.monodromy_refl]
    rfl
  right_inv e := by
    rw [← coveringMonodromy_trans_apply cov gamma.asHom.symm gamma.asHom e,
      Path.Homotopic.Quotient.symm_trans, cov.monodromy_refl]
    rfl

/-- Native covering monodromy as a permutation representation of the based
fundamental group on the covering fiber.  The proof follows Mathlib's
categorical multiplication convention: the right loop is traversed first. -/
noncomputable def coveringMonodromyRepresentation
    {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {f : E → X} (cov : IsCoveringMap f) (x : X) :
    FundamentalGroup X x →* Equiv.Perm {q : E // f q = x} where
  toFun := coveringMonodromyEquiv cov
  map_one' := by
    apply Equiv.ext
    intro e
    change cov.monodromy (Path.Homotopic.Quotient.refl x) e = e
    exact congrFun cov.monodromy_refl e
  map_mul' gamma delta := by
    obtain ⟨g0, hg⟩ := Path.Homotopic.Quotient.mk_surjective gamma.asHom
    obtain ⟨d0, hd⟩ := Path.Homotopic.Quotient.mk_surjective delta.asHom
    have hgamma : gamma = .of (Path.Homotopic.Quotient.mk g0) := CategoryTheory.End.ext hg.symm
    have hdelta : delta = .of (Path.Homotopic.Quotient.mk d0) := CategoryTheory.End.ext hd.symm
    subst hgamma hdelta
    apply Equiv.ext
    intro e
    change cov.monodromy
        ((Path.Homotopic.Quotient.mk d0).trans
          (Path.Homotopic.Quotient.mk g0)) e =
      cov.monodromy (Path.Homotopic.Quotient.mk g0)
        (cov.monodromy (Path.Homotopic.Quotient.mk d0) e)
    exact coveringMonodromy_trans_apply cov
      (Path.Homotopic.Quotient.mk d0)
      (Path.Homotopic.Quotient.mk g0) e

/-! ## Projective-null configuration readout -/

/-- The quotient covering supplies a literal permutation representation of
the based fundamental group on its finite ordered-configuration fiber. -/
noncomputable def unorderedConfigurationFiberMonodromy
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    @FundamentalGroup (Unordered Q n)
        (unorderedConfigurationTopology Q n) (Quotient.mk' p) →*
      Equiv.Perm
        {q : Ordered Q n //
          Quotient.mk' q = (Quotient.mk' p : Unordered Q n)} := by
  letI : TopologicalSpace (Ordered Q n) := orderedConfigurationTopology Q n
  letI : TopologicalSpace (Unordered Q n) := unorderedConfigurationTopology Q n
  exact coveringMonodromyRepresentation
    (unorderedProjection_isQuotientCoveringMap Q n hLC hT2).isCoveringMap
    (Quotient.mk' p)

@[simp] theorem unorderedConfigurationFiberMonodromy_apply
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p))
    (q : {r : Ordered Q n //
      Quotient.mk' r = (Quotient.mk' p : Unordered Q n)}) :
    let _ := orderedConfigurationTopology Q n
    let _ := unorderedConfigurationTopology Q n
    unorderedConfigurationFiberMonodromy Q n hLC hT2 p gamma q =
      (unorderedProjection_isQuotientCoveringMap Q n hLC hT2).isCoveringMap.monodromy
        gamma.asHom q := by
  let : TopologicalSpace (Ordered Q n) := orderedConfigurationTopology Q n
  let : TopologicalSpace (Unordered Q n) := unorderedConfigurationTopology Q n
  rfl

/-- The finite deck group acts on the ordered fiber over the selected
unordered basepoint. -/
noncomputable def unorderedConfigurationFiberDeckAction
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ) (p : Ordered Q n)
    (sigma : Equiv.Perm (Fin n))
    (q : {r : Ordered Q n //
      Quotient.mk' r = (Quotient.mk' p : Unordered Q n)}) :
    {r : Ordered Q n //
      Quotient.mk' r = (Quotient.mk' p : Unordered Q n)} := by
  refine ⟨sigma • q.1, ?_⟩
  calc
    Quotient.mk' (sigma • q.1) = Quotient.mk' q.1 := by
      apply Quotient.sound
      refine ⟨sigma, ?_⟩
      change q.1 = permute Q n sigma (permute Q n sigma.symm q.1)
      rw [permute_comp]
      simp
    _ = Quotient.mk' p := q.2

/-- Covering monodromy commutes with every finite deck reindexing of the
ordered configuration fiber.  This is proved by uniqueness of path lifts,
not postulated as an abstract deck-action field. -/
theorem unorderedConfigurationFiberMonodromy_deck_equivariant
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p))
    (sigma : Equiv.Perm (Fin n))
    (q : {r : Ordered Q n //
      Quotient.mk' r = (Quotient.mk' p : Unordered Q n)}) :
    unorderedConfigurationFiberMonodromy Q n hLC hT2 p gamma
        (unorderedConfigurationFiberDeckAction Q n p sigma q) =
      unorderedConfigurationFiberDeckAction Q n p sigma
        (unorderedConfigurationFiberMonodromy Q n hLC hT2 p gamma q) := by
  let : TopologicalSpace (Ordered Q n) := orderedConfigurationTopology Q n
  let : TopologicalSpace (Unordered Q n) := unorderedConfigurationTopology Q n
  let hquot := unorderedProjection_isQuotientCoveringMap Q n hLC hT2
  let cov := hquot.isCoveringMap
  obtain ⟨g0, hg⟩ := Path.Homotopic.Quotient.mk_surjective gamma.asHom
  have hgamma : gamma = .of (Path.Homotopic.Quotient.mk g0) := CategoryTheory.End.ext hg.symm
  subst hgamma
  apply Subtype.ext
  have hq0 : (↑g0 : C(unitInterval, Unordered Q n)) 0 = Quotient.mk' q.1 :=
    g0.source.trans q.2.symm
  have hsproj : Quotient.mk' (sigma • q.1) = (Quotient.mk' p : Unordered Q n) :=
    (unorderedConfigurationFiberDeckAction Q n p sigma q).2
  have hs0 : (↑g0 : C(unitInterval, Unordered Q n)) 0 =
      Quotient.mk' (sigma • q.1) := g0.source.trans hsproj.symm
  change (cov.liftPath ↑g0 (sigma • q.1) hs0) 1 =
    sigma • (cov.liftPath ↑g0 q.1 hq0) 1
  let deck : @ContinuousMap (Ordered Q n) (Ordered Q n)
      (orderedConfigurationTopology Q n) (orderedConfigurationTopology Q n) :=
    ⟨fun r => sigma • r,
      (orderedPermutationHomeomorph Q n sigma.symm).continuous⟩
  have hlift : deck.comp (cov.liftPath ↑g0 q.1 hq0) =
      cov.liftPath ↑g0 (sigma • q.1) hs0 := by
    apply (cov.eq_liftPath_iff' hs0).2
    constructor
    · funext t
      change Quotient.mk' (sigma • (cov.liftPath ↑g0 q.1 hq0) t) = g0 t
      calc
        Quotient.mk' (sigma • (cov.liftPath ↑g0 q.1 hq0) t) =
            Quotient.mk' ((cov.liftPath ↑g0 q.1 hq0) t) := by
          apply Quotient.sound
          refine ⟨sigma, ?_⟩
          change (cov.liftPath ↑g0 q.1 hq0) t =
            permute Q n sigma
              (permute Q n sigma.symm (cov.liftPath ↑g0 q.1 hq0 t))
          rw [permute_comp]
          simp
        _ = g0 t := congrFun (cov.liftPath_lifts ↑g0 q.1 hq0) t
    · change sigma • (cov.liftPath ↑g0 q.1 hq0) 0 = sigma • q.1
      rw [cov.liftPath_zero]
  exact congrArg (fun f => f 1) hlift.symm

/-- The endpoint in the ordered fiber obtained by lifting a based loop class
in unordered configuration space from the selected ordered basepoint. -/
noncomputable def unorderedCoveringMonodromyEndpoint
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) : Ordered Q n := by
  letI : TopologicalSpace (Ordered Q n) := orderedConfigurationTopology Q n
  letI : TopologicalSpace (Unordered Q n) := unorderedConfigurationTopology Q n
  let hquot := unorderedProjection_isQuotientCoveringMap Q n hLC hT2
  let cov := hquot.isCoveringMap
  let base : {q : Ordered Q n // Quotient.mk' q = (Quotient.mk' p : Unordered Q n)} :=
    ⟨p, rfl⟩
  exact (cov.monodromy gamma.asHom base).1

/-- The lifted endpoint lies in the permutation orbit of the ordered
basepoint. -/
theorem unorderedCoveringMonodromyEndpoint_mem_orbit
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    unorderedCoveringMonodromyEndpoint Q n hLC hT2 p gamma ∈
      MulAction.orbit (Equiv.Perm (Fin n)) p := by
  let : TopologicalSpace (Ordered Q n) := orderedConfigurationTopology Q n
  let : TopologicalSpace (Unordered Q n) := unorderedConfigurationTopology Q n
  let hquot := unorderedProjection_isQuotientCoveringMap Q n hLC hT2
  let cov := hquot.isCoveringMap
  let base : {q : Ordered Q n // Quotient.mk' q = (Quotient.mk' p : Unordered Q n)} :=
    ⟨p, rfl⟩
  have hend : Quotient.mk' (unorderedCoveringMonodromyEndpoint Q n hLC hT2 p gamma) =
      (Quotient.mk' p : Unordered Q n) := by
    exact (cov.monodromy gamma.asHom base).2
  exact hquot.apply_eq_iff_mem_orbit.mp hend

/-- The unique deck permutation read from the lifted endpoint of a based loop
class.  Homotopy invariance is inherited from Mathlib's covering monodromy,
whose input is already a path-homotopy quotient. -/
noncomputable def unorderedCoveringDeckPermutation
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) : Equiv.Perm (Fin n) :=
  Classical.choose (MulAction.mem_orbit_iff.mp
    (unorderedCoveringMonodromyEndpoint_mem_orbit Q n hLC hT2 p gamma))

/-- The selected deck permutation sends the ordered basepoint to the lifted
endpoint. -/
theorem unorderedCoveringDeckPermutation_smul
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    unorderedCoveringDeckPermutation Q n hLC hT2 p gamma • p =
      unorderedCoveringMonodromyEndpoint Q n hLC hT2 p gamma := by
  exact Classical.choose_spec (MulAction.mem_orbit_iff.mp
    (unorderedCoveringMonodromyEndpoint_mem_orbit Q n hLC hT2 p gamma))

/-- Freeness of the permutation action makes the deck readout uniquely
determined by its endpoint action. -/
theorem unorderedCoveringDeckPermutation_unique
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p))
    (sigma : Equiv.Perm (Fin n))
    (hsigma : sigma • p =
      unorderedCoveringMonodromyEndpoint Q n hLC hT2 p gamma) :
    sigma = unorderedCoveringDeckPermutation Q n hLC hT2 p gamma := by
  exact IsCancelSMul.right_cancel sigma
    (unorderedCoveringDeckPermutation Q n hLC hT2 p gamma) p
    (hsigma.trans
      (unorderedCoveringDeckPermutation_smul Q n hLC hT2 p gamma).symm)

/-- The constant based loop has trivial deck-permutation readout. -/
theorem unorderedCoveringDeckPermutation_one
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    unorderedCoveringDeckPermutation Q n hLC hT2 p 1 = 1 := by
  symm
  apply unorderedCoveringDeckPermutation_unique Q n hLC hT2 p 1 1
  change p = unorderedCoveringMonodromyEndpoint Q n hLC hT2 p 1
  let : TopologicalSpace (Ordered Q n) := orderedConfigurationTopology Q n
  let : TopologicalSpace (Unordered Q n) := unorderedConfigurationTopology Q n
  change p =
    ((unorderedProjection_isQuotientCoveringMap Q n hLC hT2).isCoveringMap.monodromy
      (Path.Homotopic.Quotient.refl (Quotient.mk' p))
      ⟨p, rfl⟩).1
  rw [(unorderedProjection_isQuotientCoveringMap Q n hLC hT2).isCoveringMap.monodromy_refl]
  rfl

/-- With Mathlib's fundamental-group multiplication convention, the deck
permutation readout is anti-multiplicative: the right loop is traversed first. -/
theorem unorderedCoveringDeckPermutation_mul
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma delta : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    unorderedCoveringDeckPermutation Q n hLC hT2 p (gamma * delta) =
      unorderedCoveringDeckPermutation Q n hLC hT2 p delta *
        unorderedCoveringDeckPermutation Q n hLC hT2 p gamma := by
  symm
  apply unorderedCoveringDeckPermutation_unique Q n hLC hT2 p (gamma * delta)
  let base : {q : Ordered Q n //
      Quotient.mk' q = (Quotient.mk' p : Unordered Q n)} := ⟨p, rfl⟩
  have hmul := DFunLike.congr_fun
    (map_mul (unorderedConfigurationFiberMonodromy Q n hLC hT2 p) gamma delta) base
  have hequiv := unorderedConfigurationFiberMonodromy_deck_equivariant
    Q n hLC hT2 p gamma
    (unorderedCoveringDeckPermutation Q n hLC hT2 p delta) base
  have hdelta :
      unorderedConfigurationFiberDeckAction Q n p
          (unorderedCoveringDeckPermutation Q n hLC hT2 p delta) base =
        unorderedConfigurationFiberMonodromy Q n hLC hT2 p delta base := by
    apply Subtype.ext
    exact unorderedCoveringDeckPermutation_smul Q n hLC hT2 p delta
  change
    (unorderedCoveringDeckPermutation Q n hLC hT2 p delta *
        unorderedCoveringDeckPermutation Q n hLC hT2 p gamma) • p =
      unorderedCoveringMonodromyEndpoint Q n hLC hT2 p (gamma * delta)
  rw [mul_smul,
    unorderedCoveringDeckPermutation_smul Q n hLC hT2 p gamma]
  change
    (unorderedConfigurationFiberDeckAction Q n p
      (unorderedCoveringDeckPermutation Q n hLC hT2 p delta)
      (unorderedConfigurationFiberMonodromy Q n hLC hT2 p gamma base)).1 = _
  rw [← hequiv]
  rw [hdelta]
  exact congrArg Subtype.val hmul.symm

/-- Deck-permutation monodromy as an honest representation into the opposite
symmetric group.  The opposite target records the native path-composition
convention rather than hiding it behind an inverse or a renamed product. -/
noncomputable def unorderedCoveringDeckMonodromy
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    @FundamentalGroup (Unordered Q n)
        (unorderedConfigurationTopology Q n) (Quotient.mk' p) →*
      (Equiv.Perm (Fin n))ᵐᵒᵖ where
  toFun gamma := MulOpposite.op
    (unorderedCoveringDeckPermutation Q n hLC hT2 p gamma)
  map_one' := congrArg MulOpposite.op
    (unorderedCoveringDeckPermutation_one Q n hLC hT2 p)
  map_mul' gamma delta := by
    apply MulOpposite.unop_injective
    exact unorderedCoveringDeckPermutation_mul Q n hLC hT2 p gamma delta

/-! ## Projective null-configuration counting vs `ZMod 2` / `ℂˣ` exchange sign -/

section ExchangeSignAndProjectiveCounting

open InfoGeometry.Canonical.FreedProjectiveAnomalyBridge
open InfoGeometry.Canonical.ProjectiveFoundation
open InfoGeometry.Topology.TwistedKTheoryAndOrientifolds

/-- Convert the sign of a permutation (`±1 : ℤˣ`) into `ZMod 2` parity
(`0` for even permutations, `1` for odd permutations). -/
def permSignToZMod2 {n : ℕ} (σ : Equiv.Perm (Fin n)) : ZMod 2 :=
  if Equiv.Perm.sign σ = 1 then 0 else 1

@[simp] theorem permSignToZMod2_one (n : ℕ) :
    permSignToZMod2 (1 : Equiv.Perm (Fin n)) = 0 := by
  simp [permSignToZMod2]

/-- Permutation parity to `ZMod 2` converts composition to addition mod 2. -/
theorem permSignToZMod2_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permSignToZMod2 (σ * τ) = permSignToZMod2 σ + permSignToZMod2 τ := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  unfold permSignToZMod2
  rw [Equiv.Perm.sign.map_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with hτ | hτ <;>
    simp [hσ, hτ, h11]

/-- `signOfZMod2Hom` recovers the integer permutation sign `Equiv.Perm.sign σ` from
`permSignToZMod2 σ`. -/
theorem signOfZMod2Hom_permSignToZMod2 {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    signOfZMod2Hom (Multiplicative.ofAdd (permSignToZMod2 σ)) = Equiv.Perm.sign σ := by
  unfold permSignToZMod2 signOfZMod2Hom
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
  · simp [hσ]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp [hσ, hne, h10]

/-- The `ZMod 2` sign double cover over the classifying groupoid of the unordered
null-configuration fundamental group, induced by `permSignToZMod2 ∘ unorderedCoveringDeckPermutation`.
While points of `TwistorSpace Q ⊂ ℙ K V` are counted modulo `Kˣ` scaling, exchange
loops around unordered configurations pick up a `ZMod 2` parity twist in this fiber. -/
noncomputable def unorderedConfigurationSignDoubleCover
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    DoubleCover
      (classifyingGroupoid
        (@FundamentalGroup (Unordered Q n)
          (unorderedConfigurationTopology Q n) (Quotient.mk' p))) where
  φ gamma := permSignToZMod2 (unorderedCoveringDeckPermutation Q n hLC hT2 p gamma.1)
  map_comp f₂ f₁ := by
    change permSignToZMod2
        (unorderedCoveringDeckPermutation Q n hLC hT2 p (f₂.1 * f₁.1)) =
      permSignToZMod2 (unorderedCoveringDeckPermutation Q n hLC hT2 p f₂.1) +
        permSignToZMod2 (unorderedCoveringDeckPermutation Q n hLC hT2 p f₁.1)
    rw [unorderedCoveringDeckPermutation_mul, permSignToZMod2_mul, add_comm]

/-- Functorial `±1 ∈ ℂˣ` sign bundle on the `CategoryTheory.Groupoid` `CatObj` of the
unordered null-configuration fundamental group (`DoubleCover.toSignFunctor`). -/
noncomputable def unorderedConfigurationExchangeSignFunctor
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    FunctorialLineCocycle
      (CatObj
        (classifyingGroupoid
          (@FundamentalGroup (Unordered Q n)
            (unorderedConfigurationTopology Q n) (Quotient.mk' p))))
      ℂ :=
  (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).toSignFunctor

/-- Exchange monodromy sign homomorphism `π₁(Unordered Q n) →* ℂˣ`, landing in
`{±1} ⊂ ℂˣ` via the `ZMod 2` sign double cover. -/
noncomputable def unorderedConfigurationExchangeSignHom
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n) :
    @FundamentalGroup (Unordered Q n)
        (unorderedConfigurationTopology Q n) (Quotient.mk' p) →* ℂˣ where
  toFun gamma :=
    (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).sign ⟨gamma, rfl⟩
  map_one' := by
    change (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).sign ⟨1, rfl⟩ = 1
    unfold DoubleCover.sign unorderedConfigurationSignDoubleCover
    dsimp only
    rw [unorderedCoveringDeckPermutation_one, permSignToZMod2_one, ofAdd_zero, map_one, map_one]
  map_mul' gamma delta := by
    change (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).sign
        ((classifyingGroupoid _).comp ⟨gamma, rfl⟩ ⟨delta, rfl⟩) = _
    exact (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).sign_comp
      ⟨gamma, rfl⟩ ⟨delta, rfl⟩

/-- `unorderedConfigurationExchangeSignHom` agrees with `DoubleCover.toSignFunctor` on `CatObj`. -/
theorem unorderedConfigurationExchangeSignFunctor_map
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    (unorderedConfigurationExchangeSignFunctor Q n hLC hT2 p).map
        (X := ⟨()⟩) (Y := ⟨()⟩) ⟨gamma, rfl⟩ =
      unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma :=
  rfl

/-- `unorderedConfigurationExchangeSignHom` equals the cast permutation sign of the
covering deck permutation. -/
theorem unorderedConfigurationExchangeSignHom_eq_permSign
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma =
      Units.map (Int.castRingHom ℂ).toMonoidHom
        (Equiv.Perm.sign (unorderedCoveringDeckPermutation Q n hLC hT2 p gamma)) := by
  change
    (unorderedConfigurationSignDoubleCover Q n hLC hT2 p).sign ⟨gamma, rfl⟩ =
      Units.map (Int.castRingHom ℂ).toMonoidHom
        (Equiv.Perm.sign (unorderedCoveringDeckPermutation Q n hLC hT2 p gamma))
  unfold DoubleCover.sign unorderedConfigurationSignDoubleCover
  dsimp only
  rw [signOfZMod2Hom_permSignToZMod2]

/-- Every exchange monodromy sign lies in `{±1} ⊂ ℂˣ`. -/
theorem unorderedConfigurationExchangeSignHom_mem_pm_one
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma = 1 ∨
      unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma = -1 := by
  rw [unorderedConfigurationExchangeSignHom_eq_permSign]
  rcases Int.units_eq_one_or
      (Equiv.Perm.sign (unorderedCoveringDeckPermutation Q n hLC hT2 p gamma)) with
    h | h <;> simp [h]

/-- Every exchange monodromy sign squares to `1` in `ℂˣ`. -/
theorem unorderedConfigurationExchangeSignHom_sq_eq_one
    [TopologicalSpace V]
    (Q : QuadraticForm K V) (n : ℕ)
    (hLC : @LocallyCompactSpace (Ordered Q n)
      (orderedConfigurationTopology Q n))
    (hT2 : @T2Space (Ordered Q n) (orderedConfigurationTopology Q n))
    (p : Ordered Q n)
    (gamma : @FundamentalGroup (Unordered Q n)
      (unorderedConfigurationTopology Q n) (Quotient.mk' p)) :
    (unorderedConfigurationExchangeSignHom Q n hLC hT2 p gamma) ^ 2 = 1 := by
  rcases unorderedConfigurationExchangeSignHom_mem_pm_one Q n hLC hT2 p gamma with h | h <;>
    simp [h]

/-- A projective representation `ρ` that preserves `Q` up to a unit scalar (`Q (ρ g v) = u.1 * Q v`)
induces a well-defined action `ρ.projectivizationAction g` preserving the projective null locus
`IsNull Q` on `ℙ K V` (so `NullOrderedConfiguration Q n` counts points modulo `Kˣ` scaling while
the projective cocycle `ρ.multiplier` vanishes on rays). -/
theorem nullProjective_ray_invariant
    {G : Type*} [Group G]
    (Q : QuadraticForm K V)
    (ρ : ProjectiveRepresentation K G V)
    (hQ : ∀ (g : G) (v : V), ∃ u : Kˣ, Q (ρ g v) = u.1 * Q v)
    (g : G) (p : ℙ K V) (hp : InfoGeometry.Twistor.IsNull Q p) :
    InfoGeometry.Twistor.IsNull Q (ρ.projectivizationAction g p) := by
  refine Projectivization.ind (p := p) ?_ hp
  intro v hv hpv
  change InfoGeometry.Twistor.IsNull Q (ρ.projectivizationMap g (Projectivization.mk K v hv))
  rw [ρ.projectivizationMap_mk g v hv, InfoGeometry.Twistor.isNull_mk_iff]
  obtain ⟨u, hu⟩ := hQ g v
  have hqv : Q v = 0 := (InfoGeometry.Twistor.isNull_mk_iff Q v hv).mp hpv
  change Q (ρ g v) = 0
  rw [hu, hqv, mul_zero]

/-- Bidirectional ray-nullity invariance under a scalar-conformal projective representation. -/
theorem nullProjective_ray_invariant_iff
    {G : Type*} [Group G]
    (Q : QuadraticForm K V)
    (ρ : ProjectiveRepresentation K G V)
    (hQ : ∀ (g : G) (v : V), ∃ u : Kˣ, Q (ρ g v) = u.1 * Q v)
    (g : G) (p : ℙ K V) :
    InfoGeometry.Twistor.IsNull Q (ρ.projectivizationAction g p) ↔
      InfoGeometry.Twistor.IsNull Q p := by
  refine Projectivization.ind (p := p) ?_
  intro v hv
  change InfoGeometry.Twistor.IsNull Q (ρ.projectivizationMap g (Projectivization.mk K v hv)) ↔
    InfoGeometry.Twistor.IsNull Q (Projectivization.mk K v hv)
  rw [ρ.projectivizationMap_mk g v hv, InfoGeometry.Twistor.isNull_mk_iff,
    InfoGeometry.Twistor.isNull_mk_iff]
  obtain ⟨u, hu⟩ := hQ g v
  change Q (ρ g v) = 0 ↔ Q v = 0
  rw [hu]
  exact mul_eq_zero_iff_left u.ne_zero

end ExchangeSignAndProjectiveCounting

end InfoGeometry.Twistor.ProjectiveNullConfigurationDeckMonodromy

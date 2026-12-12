# Naudts exponential arcs: epistemic compilation against the current checkout

Status: source-aligned audit and typed extension contract. This document does
not promote the general von Neumann algebra theorem to a finite-matrix or
filtered-colimit theorem.

Source: J. Naudts, [*Exponential arcs in manifolds of quantum states*](https://doi.org/10.3389/fphy.2023.1042257), *Frontiers in Physics* 11 (2023), 1042257. The paper studies faithful normal states on a sigma-finite von Neumann algebra in standard form. It defines exponential arcs relative to a divergence, proves that self-adjoint elements generate arcs for Araki relative entropy, identifies their initial tangent response, and derives the Kubo–Mori metric from the relative-entropy geometry. It also states that exponential arcs are geodesics for the e-connection and that convex state mixtures are m-geodesics. See the [article](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2023.1042257/full), especially Sections 5, 8, 10, 13–16.

## 1. Claim ledger

| Claim | Exact scope | Current status |
|---|---|---|
| Faithful normal states form the state manifold for a sigma-finite von Neumann algebra in standard form | Topological/operator-algebraic state carrier | Literature result; no single repository declaration found formalizing this entire carrier |
| An exponential arc depends on a chosen divergence and satisfies the paper's relative-entropy affine identity | Definition involving a state path and divergence | Literature definition; not interchangeable with radial mixing |
| For Araki relative entropy, each self-adjoint algebra element generates an exponential arc | General sigma-finite von Neumann algebra, natural positive cone, Araki relative entropy | External theorem; the current finite matrix Gibbs owners do not establish this general theorem |
| Two-point divergence identity along a finite Gibbs exponential family | Full complex matrix algebra, positive dimension, fixed self-adjoint `H`, CFC normalized Gibbs densities | Kernel-verified by `relativeLogTrace_between_normalizedGibbsDensities`; finite-dimensional Umegaki identity only |
| The initial derivative is the centered response and the induced metric is Kubo–Mori | General standard-form setting in the paper | External result in that generality; a finite noncommutative Gibbs Hessian specialization is kernel-checked below |
| Exponential arcs are e-geodesics; affine mixtures are m-geodesics, with dual connections | Paper's quantum statistical manifold and its specified metric/connections | External result; no general connection on a von Neumann state manifold is identified by the finite radial-flow owner |
| The finite real radial mixture `radialMix` is a Naudts exponential arc | Finite real matrices | Not established; `RealMatrixGibbsRadialChart` only supplies a pointwise logarithmic Gibbs realization and explicitly leaves path regularity/entropy monotonicity open |

## 2. Existing Lean proof chain

The current checkout already proves a substantive finite-dimensional,
noncommutative analogue of the paper's Hessian conclusion. It should be reused
rather than duplicated.

1. `InfoGeometry.OperatorAlgebra.NoncommutativeDuhamelDerivative` and its
   continuity/Frechet bridge construct the actual ordered Duhamel derivative of
   the exponential. No commutation of the Hamiltonian and insertion is assumed.
2. `InfoGeometry.Canonical.NoncommutativeGibbsNormalizedBKMTwoPointBridge`
   identifies the normalized two-point derivative with the Kubo–Mori pairing.
3. `InfoGeometry.Canonical.NoncommutativeGibbsCenteredBKMCovariance` centers
   that pairing by subtracting the product of first moments.
4. `InfoGeometry.Canonical.NoncommutativeGibbsBKMHessianBridge` proves
   `secondFDeriv_logPartition_apply_eq_centeredBKM`: for finite complex
   operator matrices, a self-adjoint Hamiltonian with positive Gibbs
   partition, a self-adjoint first direction, and a second direction, the real
   second derivative of the actual additive log-partition equals the centered
   BKM covariance. Its proof differentiates the actual normalized response;
   it does not store the desired identity in a hypothesis.
5. `InfoGeometry.Thermo.RealMatrixGibbs` separately proves the real full-matrix
   first variation of the trace-normalized exponential using the same ordered
   Duhamel mechanism. `RealMatrixGibbsOrbit` proves entropy and polynomial
   trace-moment invariance along its finite orthogonal conjugacy orbits.
6. `InfoGeometry.Canonical.MatrixGibbsEntropy.relativeLogTrace_between_normalizedGibbsDensities`
   now proves, from the actual CFC logarithms and trace-one normalization,
   \[
   D(\rho_{\beta_1}\Vert\rho_{\beta_2})
   =(\beta_2-\beta_1)\operatorname{Tr}(\rho_{\beta_1}H)
     +\log Z(\beta_2)-\log Z(\beta_1),
   \qquad \rho_\beta=Z(\beta)^{-1}e^{-\beta H}.
   \]
   This is the exact finite-dimensional Gibbs exponential-family divergence
   identity. It is not the general Araki definition or an infinite-stage
   entropy theorem.

These are related finite-dimensional results on explicitly named carriers.
They do not construct the general standard form, natural positive cone,
Araki relative modular operator, or the e/m connections of Naudts's paper.

### Exhaustive current-checkout owner search

The search traversed every existing `.lean` file reachable beneath the
checkout root, including ignored files and nested dependency directories;
`.git` object contents were excluded. It observed 934,169 Lean files in that
filesystem view: 596,800 under `external_refs/`, 216,880 under `.lake/`,
29,144 under `lean/`, 27,112 under `src/`, 1,076 under `proofs/`, and the
remainder in historical, generated, runtime, recovery, and scratch surfaces.
These are inventory observations, not counts of maintained project modules.

The exact lexical scan for `Naudts`, `exponential arc`, `exponential_arc`,
and `exponentialarc` returned 60 files across the whole checkout. Thirty-four
were under `external_refs/`, two were fold-audit temporaries, and maintained
source hits were mostly unrelated “Dual Exponential Architecture” imports
and re-exports. The sole maintained Lean owner that names Naudts's arcs is
`Thermo/RealStateOrbitExponentialTangents.lean`; its header explicitly says
it does not formalize them. The 2023 article itself is not a Lean
implementation in the searched source surfaces.

Broader maintained-source scans found 330 files with Araki, standard form,
natural-cone, or sigma-finite terminology; 392 with Kubo–Mori/BKM,
Gibbs-Hessian, or `secondFDeriv` terminology; and 1,259 with filtered/direct
limit terminology. These lexical hits are navigation results, not theorem
evidence. Candidate owners were checked by carrier, declarations,
hypotheses, and proof bodies; irrelevant and archival matches were kept
separate from current source.

The finite Hessian owner exists byte-for-byte in both configured source lanes:
`lean/InfoGeometry/Canonical/NoncommutativeGibbsBKMHessianBridge.lean` and
`src/InfoGeometry/Canonical/NoncommutativeGibbsBKMHessianBridge.lean` compare
identically. The canonical owner was compiled in this task with the locked
file checker. The second lane's identical contents are a source comparison,
not a separate compile result.

### Existing typed inductive-colimit infrastructure

The checkout contains a typed filtered GNS/Tomita chain, which must be reused
in any infinite-dimensional extension:

1. `Canonical/FilteredStarAlgebraDirectLimit.lean` supplies a filtered
   algebraic star-system and direct-limit carrier.
2. `Canonical/FilteredGNSAlgebraicColimitRepresentation.lean` descends
   compatible finite-stage GNS representations to bounded operators on a
   global filtered GNS Hilbert colimit.
3. `Canonical/FilteredGNSRepresentedCStarClosure.lean` takes the
   operator-norm closure of that represented algebraic image and proves
   density. Its contract distinguishes this completed represented image
   from the raw algebraic colimit.
4. `Canonical/FilteredGNSRepresentedCStarStateCompletion.lean` connects
   states on the represented C-star carrier to Mathlib GNS completions.
5. `Canonical/FilteredGNSRepresentedCStarModularAutomorphism.lean` transports
   supplied star-automorphisms and flows across the represented completion.
6. `Canonical/FilteredGNSTomitaRealColimit.lean` constructs a natural
   transformation of stagewise closed Tomita operators and descends it
   through a native `ModuleCat ℝ` colimit, under explicit compatible-state
   and closability hypotheses. `CuntzGNSFilteredTomitaColimit.lean` exposes
   its Cuntz specialization and stage-inclusion law.
7. `Canonical/AlgebraicKMSStateColimit.lean` proves an algebraic KMS boundary
   identity for a weighted trace on a particular matrix colimit. Its header
   disclaims a logarithm, one-parameter analytic flow, and a completed
   C-star KMS state.
8. `Canonical/FiniteSeedGibbsCStarStates.lean` constructs a compatible
   `ContinuousStarInductiveSystem.CompatibleStateFamily` of finite-stage Gibbs
   states, with `finiteSeedStageState_transition` and its readback theorem.
   This is an actual state-family path parameterized by inverse temperature
   when combined with the existing `finiteSeedCompatibleStageStates`; it is
   not by itself a descended relative-entropy arc.

The former `FilteredGNSCompletionKMSState` module was removed after a
repo-owned import/consumer search found no uses of its `Data` structure or
derived declarations. That structure stored a supplied state, modular flow,
and the target KMS boundary identity as fields, so it was not a construction
of a completed-carrier KMS state. The concrete finite-seed owner below remains
the constructive KMS path; no general completed-carrier KMS theorem is
claimed in its place.

Thus the repository already has real filtered categories, compatible state
families, algebraic colimits, GNS/Hilbert completions, a represented C-star
closure, modular-flow transport, and a closed-Tomita colimit. It would be
incorrect to say that no typed infinite-stage architecture exists. These
owners still do not identify their represented C-star closure with the
von Neumann algebra in Naudts's standard-form theorem, nor construct Araki
relative entropy and its exponential arcs compatibly at each stage. The
remaining work is a bridge beyond an existing categorical skeleton:

```text
existing filtered C*-stage system and compatible states
  → existing represented GNS/C*-closure and closed-Tomita colimit
  → missing identification/representation as a specified von Neumann algebra
  → missing normality and faithful-normal-state conclusions on that target
  → existing compatible Gibbs state families and a constructed, compatible
    finite two-temperature CFC log-difference on the concrete propagated
    Hamiltonian diagram
  → missing stage-compatible Araki relative entropy/exponential-arc data
  → missing proof that the descended path satisfies Naudts's arc identity
     and that its second variation is the target Kubo–Mori form.
```

The finite Gibbs Hessian proof is the right finite-dimensional analogue for
the metric identity. The concrete propagated matrix tower now also proves
successor compatibility of the actual CFC log-difference and stage
independence of its algebraic-colimit readback. These results still do not
fill the completion, normality, or Araki-entropy compatibility steps.

## 3. Mandatory typed treatment of infinite-dimensional extensions

An infinite-dimensional statement must not be encoded as an untyped jump from
finite matrices. The appropriate *conditional target* is a genuinely specified
diagram and descent problem.

Let `I` be a small filtered category, `A : I ⥤ C` a diagram in a category of
unital involutive algebras (with the precise norm/order structure chosen for
the intended result), and `φᵢⱼ : Aᵢ ⟶ Aⱼ` its transition morphisms. For each
stage and parameter `t`, a candidate state functional is a linear map
`γᵢ,t : Aᵢ → ℂ`. The first compatibility obligation is

```text
for every f : i ⟶ j,       γⱼ,t ∘ A.map f = γᵢ,t.
```

For a reference family and generator family, the corresponding exponential
arc identity must also be preserved by every transition map. Only after these
equalities are proved can the compatible functionals descend through the
algebraic colimit's universal property. A von Neumann-state conclusion then
requires additional theorems showing that the descended functional is
positive, unital, continuous in the relevant topology, and normal on a
specified von Neumann completion. Araki relative entropy, modular operators,
and the Kubo–Mori form must be constructed on that target and shown compatible
with the stage maps. None of those properties follows from algebraic colimit
descent alone.

The filtered GNS/Tomita chain above is the relevant typed system to extend.
`DirectLimitSuperClosureLemmas` and `Canonical/TensorTowerColimit` remain
examples for other algebraic carriers, but are not substitutes for that
GNS/C-star system. None of these categorical constructions alone proves that
a represented C-star closure is a von Neumann algebra, that a functional is
normal there, or that Araki entropy and Naudts arcs descend. A
`CategoryTheory.Limits` colimit is relevant only together with its actual
diagram and proven compatibility data.

In particular, Naudts's theorem assumes a sigma-finite von Neumann algebra; it
does **not** assume that the algebra is an inductive limit of finite-dimensional
matrix algebras. Requiring such a finite-stage presentation would restrict the
theorem to a smaller class and cannot be imposed as a universal reformulation.
For a specific AF/UHF or otherwise presented algebra, that presentation can be
added as explicit hypotheses and pursued through a typed filtered diagram.
For a general von Neumann algebra, the standard-form theorem remains the
correct target and needs an operator-algebraic carrier rather than an invented
finite-stage approximation.

## 4. Dependency order and open debt

The proved finite dependency chain is

```text
finite operator algebra + positive Gibbs partition
  → Duhamel Frechet derivative
  → normalized two-point response
  → centered BKM covariance
  → second derivative of finite log-partition,
  alongside the two-point finite Gibbs relative-log identity.
```

The proposed infinite extension is conditional and separate:

```text
specified filtered involutive-algebra diagram
  → compatible stagewise functionals and arc data
  → algebraic-colimit descent
  → proved ordered/norm completion and normality
  → standard-form/modular data and Araki relative entropy
  → infinite-dimensional exponential-arc and metric theorem.
```

The second chain has no edge from the finite chain until the diagram,
compatibility maps, completion, normality proof, and transport of relative
entropy are provided. In particular, finite BKM Hessian equality is not a
proof of the general Naudts theorem.

## 5. Formalization disposition

- **[kernel_verified]** `relativeLogTrace_between_normalizedGibbsDensities`
  gives the exact two-point relative-log identity for the finite normalized
  Gibbs family. It is a finite matrix theorem, not an Araki-colimit theorem.
- **[kernel_verified]** Finite noncommutative Gibbs log-partition Hessian equals
  centered BKM covariance, with the exact hypotheses of
  `secondFDeriv_logPartition_apply_eq_centeredBKM`.
- **[accepted_limited_scope]** `FiniteSeedGibbsColimit` constructs the later
  Hamiltonian as the actual `rawMap` image, proves Hermitian preservation from
  the star-map law, and proves compatibility of the two-temperature CFC
  log-difference through successor maps and along the propagated Hamiltonian
  diagram. Its transport theorems take only the actual seed self-adjointness
  and stage-order premises; the later-stage Hamiltonian, its self-adjointness,
  and the transport equality are proved internally instead of being supplied
  as proof-wrapper arguments. Self-adjointness of an arbitrary input seed is
  retained as a mathematical precondition. The colimit readback remains an
  algebraic matrix-colimit result.
- **[accepted_limited_scope]** Existing real full-matrix Gibbs derivative,
  finite orbit invariants, and logarithmic chart are relevant supporting
  owners, each with its own carrier and hypotheses.
- **[bucket_3_open_debt]** Naudts's general standard-form Araki exponential
  arc, its full e/m dual connection geometry, and any filtered-colimit
  extension to an infinite-dimensional operator algebra.
- **[bucket_3_open_debt]** The existing concrete Cuntz matrix filtered model
  carries the finite two-temperature relative-log observable through its
  transitions, but does not yet construct a descended Araki/Umegaki relative
  entropy on a represented C-star or von Neumann completion, nor identify
  that completion with a von Neumann algebra having the required normality and
  standard-form data.

The current change proves the finite two-point Gibbs identity in its existing
matrix entropy owner and carries the actual two-temperature CFC log-difference
through the concrete matrix-tower transitions. It reuses the established
Hessian, finite Gibbs state, and filtered GNS owners. The categorical contract
records the remaining completion, normality, and Araki-entropy obligations
without claiming an absent universal filtered-colimit entropy model.

For the seed-propagated Hamiltonian, the target matrix at stage `n` is defined
as the iterated concrete successor image. Its Hermiticity and successor
compatibility are proved by induction from the seed's self-adjointness and the
star-map law. The finite-seed transport APIs therefore do not accept a later
Hamiltonian, a separate proof of its Hermiticity, or an equality identifying it
with the transition image. The general theorem for an arbitrary Hamiltonian
family retains the compatibility condition: arbitrary families need not be
compatible, so that condition is mathematical input rather than a redundant
proof wrapper. Likewise, the finite CFC theorem retains continuity on the
source spectrum, and seed-level theorems retain self-adjointness of the input
Hamiltonian.

Validation for this change:

- `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/MatrixGibbsEntropy.lean` — passed.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.MatrixGibbsEntropy` — passed; the target and dependency graph built successfully. Pre-existing warnings appeared in dependencies, including a local-change warning for the `LeanArchitect` dependency; no warning was emitted for the changed owner.
- `python3 tools/infra/axiom_audit.py --fail-on-gaps lean/InfoGeometry/Canonical/MatrixGibbsEntropy.lean` — passed; zero `sorry`/`admit`/`axiom` debt in the owner source.
- A temporary importer using Lean `#print axioms` checked the new declaration directly: exactly `propext`, `Classical.choice`, and `Quot.sound`.
- `python3 tools/infra/axiom_check.py InfoGeometry.Canonical.MatrixGibbsEntropy --json` — module check passed. The tool's JSON includes the diagnostic text `missing native module result` despite `passed: true` and exit code 0; direct declaration-level output above is the axiom evidence.
- `git diff --check -- lean/InfoGeometry/Canonical/MatrixGibbsEntropy.lean docs/NAUDTS_EXPONENTIAL_ARCS_EPISTEMIC_COMPILATION.md` — passed.

The follow-up finite-seed integration was checked with these final commands:

- `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/CuntzMatrixCompatibleStateNet.lean` — passed.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.CuntzMatrixCompatibleStateNet` — passed.
- `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/GibbsParityTower.lean` and `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.GibbsParityTower` — passed.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.FiniteSeedGibbsColimit` — passed, including the new concrete two-temperature successor transport.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.FiniteSeedGibbsCStarStates` — passed after updating its consumer to derive later-stage Hermiticity from the owned `rawMap_preserves_isHermitian` theorem.
- `python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.FiniteSeedGibbsTomitaClosability` — passed after the same API migration.
- `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/FiniteSeedGibbsAudit.lean` — passed. Its 23 declaration-level `#print axioms` results contain only `propext`, `Classical.choice`, and `Quot.sound`.
- `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/MatrixGibbsCompatibleCStarState.lean` — passed after removing its redundant arbitrary-family compatibility constructor. The sole compatible finite-seed C⋆ family owner is `FiniteSeedGibbsCStarStates.finiteSeedCompatibleStageStates`, which constructs all stages from one seed without a supplied transition-compatibility proof.
- `python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Canonical/FiniteSeedGibbsAudit.lean` — passed; its 23 declaration-level `#print axioms` results contain only `propext`, `Classical.choice`, and `Quot.sound`.

These are targeted owner and consumer checks. They do not constitute a
whole-repository build or certify all historical files in the checkout.

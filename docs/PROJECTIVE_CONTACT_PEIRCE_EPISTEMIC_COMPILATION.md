# Projective contact, Fenchel incidence, and Peirce grading: epistemic compilation

## Intake and disposition

This document audits the user-supplied synthesis beginning “Points are just the
intercepts of lines,” including its proposed Arnold contact module, the
five-graded operator algebra, and the asserted Klein/Grothendieck unification.
It treats supplied Lean snippets as candidate source, not as evidence that they
compile. Repository source and locked build output are the proof authorities.

The strongest integrated result added for this intake is
[`ThreeHorizonIntegerFiveGradingBridge.lean`](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/ThreeHorizonIntegerFiveGradingBridge.lean).
It states the five grouped Peirce sectors as explicit integer commutator-weight
equations over an arbitrary `[Ring B]`, and reconstructs the element from those
five sectors. It reuses the existing three-horizon owners. It does not assert a
physical interpretation, a twistor realization, a Hodge theorem, a parabolic
quotient, or a universal identification among the theories in the intake.

## Claim ledger

| ID | Atomic claim | Repository owner / source | Status and exact boundary |
|---|---|---|---|
| P1 | Orthogonal idempotents `P1`, `P2` with `P1*P2=P2*P1=0` determine a complementary waist and nine Peirce corners. | `OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset`: `peirce_complement_triad`, `peirce_nine_block_decomposition` | `[kernel_verified]` in the owner’s ring carrier. This is finite algebra, not a Hilbert-space or Hodge decomposition. |
| P2 | For `H=P1-P2`, the nine corners have weights `-2,-1,0,1,2` under `X ↦ HX-XH`; grouping equal weights yields five sectors. | `peirce_corner_weyl_weights`; added `peirce_five_integer_weight_decomposition` | `[kernel_verified]`. The added theorem uses integer scalar multiplication and `[Ring B]`; no real eigenspace or division by 2 is required. Existing `Core.TripotentIntegerGrading` separately owns a real-linear eigenspace/direct-sum API with its own scalar-module assumptions. |
| P3 | A commutator between the two grade `+1` paths is a signed difference of ordered paths through `P0`, supported in the `(1,2)` corner. | `peirce_two_path_commutator_determinant`; `Core.TripotentCornerGeneration` (`commutator_posOne_factorization`, `commutator_posOne_mem_grade_two`) | `[kernel_verified]`. The result is a containment/formula; it does not prove the commutator is nonzero. Cancellation may make it zero. |
| P4 | Peirce block products contract when middle indices agree and vanish when the middle corners are orthogonal. | `Core.TripotentCornerGeneration` and the three-horizon Peirce owner | `[kernel_verified]` for the declared corner hypotheses. Calling these products “twistor incidence” or “Plücker blades” is interpretation, not a theorem about twistors. |
| P5 | A decomposable two-vector in dimension four satisfies the Klein/Plücker quadratic relation. | `Projective.KleinQuadricPlucker`: `kleinQ_pluckerLine` | `[kernel_verified]` on its explicit finite-dimensional commutative-ring carrier. It does not identify arbitrary Peirce blocks with bivectors or prove an operator-algebraic Klein correspondence. |
| P6 | A homogeneous primal graph point paired with a dual hyperplane gives the negative Fenchel gap; zero pairing is equivalent to Fenchel–Young equality. | `Geometry.LegendreDuality`: `projectivePairing_legendreDualHyperplane_primalGraphPoint`, `fenchelYoungEquality_iff_projectiveIncident` | `[kernel_verified]` in the real topological-dual pairing carrier used by that owner. The identity is exact; a general Bregman divergence is not automatically the Fenchel–Young gap. |
| P7 | The contact Legendre map is an involution and negates the contact one-form under its tangent map. | `Canonical.KleinErlangenSphereContactAndBinaryForms`: `klein_sec9_contact_legendre_unification` | `[kernel_verified]` for the owner’s explicit finite-dimensional coordinate model. Its coordinate order is `(x,z,p)`, unlike the intake’s `(x,p,z)`; a coordinate permutation relates the presentations. |
| P8 | The ratio of two secant-line minors recovers an affine slope/intercept expression when the denominator is nonzero. | Candidate `plucker_minors_ratio_equals_legendre_transform`; existing Plücker and contact owners | `[accepted_limited_scope]` as elementary affine algebra, but the proposed theorem is not a Legendre–Fenchel theorem by itself. Convexity, a conjugate, supporting-hyperplane contact, and a map to the projective incidence owner are separate requirements. No duplicate module was added. |
| P9 | Arnold’s ideal-fluid description uses geodesics on volume-preserving diffeomorphism groups; Khesin–Misiołek–Modin also treat density geometry, Wasserstein geometry, Fisher–Rao geometry, and infinite-dimensional manifold structures. | Khesin–Misiołek–Modin, *Information Geometry of Diffeomorphism Groups*, [arXiv:2411.03265](https://arxiv.org/abs/2411.03265); local selected finite models in `Canonical.KhesinMisiolekModinInformationGeometryBridge` | `[accepted_limited_scope]` for the source’s subject and for the explicitly encoded finite models. The source itself distinguishes these geometric settings; it does not say they are literally one object. Infinite-dimensional Fréchet/Sobolev results require their own analytic hypotheses and are not consequences of the finite Peirce theorems. |
| P10 | The Klein/twistor correspondence associates complexified spacetime points with projective lines in twistor space, and null separation with intersection of the corresponding curves in the stated flat setting. | Primary survey, *Twistor theory at fifty*, [Proc. R. Soc. A](https://pmc.ncbi.nlm.nih.gov/articles/PMC5666237/), especially its discussion of the incidence relation and Klein correspondence | `[accepted_limited_scope]` as classical geometry with complexification and reality-condition qualifications. It is not a theorem about the repository’s arbitrary associative ring. |
| P11 | “Theories are literally the same object,” “points do not exist,” “noncommutativity is space,” Peirce grades are twistor incidence, and an operator grading is Deligne’s mixed-Hodge weight filtration. | No single common carrier/map or compatibility theorem supplied by the intake or found in the relevant owners above. | `[bucket_3_open_debt]` as unproved identifications; the universal formulations are overstatements. To promote any one, specify both carriers, construct the map, and prove the required incidence/operation/filtration compatibility. |
| P12 | The pasted `ErlangenGrothendieckFiltrationBridge` proves a Levi quotient and a three-step nilpotence theorem. | Pasted candidate only | `[countermodel_found]` for the claim that the pasted code proves these conclusions: it defines predicates for vanishing positive Peirce components and shows some closure implications, but supplies neither a quotient construction/isomorphism nor the stated nilpotence theorem. A closure implication on predicates alone is not a constructed subring/ideal quotient. |

## Ground-truth contract for the integrated Lean theorem

```text
Carrier: associative unital ring B
Inputs: P1 P2 Z : B; P1²=P1, P2²=P2, P1P2=0, P2P1=0
Waist: P0 is the existing owner’s complement 1-P1-P2
Euler element: H_weyl P1 P2 = P1-P2
Bracket convention: comm X Y = X*Y - Y*X
Statement: the five grouped Peirce expressions have integer weights
           -2,-1,0,1,2 under comm H, and their sum is Z
Owner dependencies: peirce_corner_weyl_weights and
                    peirce_nine_block_decomposition
Excluded: analytic spectrum, Hodge cohomology, star positivity, modular
          commutant, TKK identification, projective/twistor map, physics
          interpretation, weight-filtration quotient
```

The theorem is not a replacement for the repository’s native real-linear
`adGrade` structure: it makes a weaker-scalar but broader-ring statement. That
choice is deliberate, because arbitrary rings do not have a real module
structure. Conversely, the real eigenspace API cannot be specialized to every
ring without additional scalar structure.

## Actual dependency graph

```mermaid
flowchart TD
  Idem["P1/P2 orthogonal idempotents"] --> Waist["Complementary waist and 9-corner reconstruction"]
  Waist --> Weights["Corner commutator weights"]
  Waist --> Paths["Ordered two-path commutator identity"]
  Weights --> IntegerBridge["Five grouped integer-weight equations"]
  Plucker["Finite-dimensional decomposable 2-vector"] --> Klein["Klein quadratic relation"]
  Convex["Primal graph and dual potential"] --> Pairing["Projective pairing = negative Fenchel gap"]
  Pairing --> FY["Incidence iff Fenchel–Young equality"]
  Jet["Finite-dimensional contact-jet coordinates"] --> Legendre["Contact involution and contact-form sign"]
  IntegerBridge -. "no map established" .-> Klein
  IntegerBridge -. "no map established" .-> Legendre
  IntegerBridge -. "no map established" .-> Pairing
```

Dashed edges are explicitly *not* proof dependencies. No theorem currently in
this compilation identifies Peirce corners with Plücker coordinates, contact
jets, convex dual points, density cosets, or twistor lines.

## Scope corrections to the supplied narrative

1. **Twistor qualification.** The Klein quadric is the Plücker image of
   `Gr(2,4)`; its relation to complexified compactified Minkowski space belongs
   to the twistor correspondence with incidence and suitable real structures.
   “Spacetime is the Klein quadric” is shorthand for that qualified model, not
   equality with an arbitrary spacetime manifold. In the cited survey, a point
   in complexified spacetime corresponds to a projective line `CP¹` in twistor
   space, and null separation corresponds to intersecting lines in the stated
   setting.
2. **Legendre qualification.** Fenchel–Young equality is exactly projective
   incidence in the local owner. A generic point/slope pair need not satisfy
   equality; convexity and the appropriate subgradient relation matter.
   The gap is nonnegative only under the corresponding conjugacy/majorization
   assumptions. It is not universally a two-point Bregman divergence.
3. **Arnold contact qualification.** The coordinate identity for the contact
   form is algebraic/differential-coordinate data. It proves preservation of
   the contact distribution in the owner model, not global convex duality,
   optimization, or a projective Plücker ratio theorem.
4. **Peirce qualification.** The off-diagonal blocks are nonzero only in
   suitable noncommutative examples; orthogonal idempotents alone do not imply
   nonzero incidence. Nor does abstract ring noncommutativity mean every
   off-diagonal corner for every chosen triad is nonzero.
5. **Filtration qualification.** A five-grading can induce candidate filtered
   pieces, but an associated graded object, an ideal quotient, Levi
   decomposition, and nilpotence class each require separate definitions and
   proofs. Deligne’s weight filtration is additional geometric/cohomological
   data and is not identified by matching five labels.
6. **Homogeneous-space qualification.** To say density space is a quotient
   `Diff/SDiff`, one must state the action, regularity class, orbit, stabilizer,
   and quotient construction. The KMM source studies such structures in
   specified infinite-dimensional categories; this does not make them
   instances of the Peirce ring theorem without a proved representation.

## Literature and Alexandria evidence

The KMM source is the 2024 monograph [arXiv:2411.03265](https://arxiv.org/abs/2411.03265).
Its abstract presents hydrodynamics, optimal transport, and Fisher–Rao
information geometry as related but distinct geometric-analysis settings and
states that it introduces topology, smooth structures, and dynamics for the
corresponding infinite-dimensional manifolds. This supports studying bridges;
it does not support asserting an identity of carriers.

The twistor source used here is the review “Twistor theory at fifty: from
contour integrals to twistor strings” ([Proc. R. Soc. A](https://pmc.ncbi.nlm.nih.gov/articles/PMC5666237/)).
It records the point/projective-line and null-separation/intersection
correspondences, while separately discussing curved-space integrability and
reality conditions. These conditions are material to the scope of the claim.

Alexandria retrievals and declaration-graph lookups are navigation evidence
only. The relevant repository declarations were checked in source. The local
Arango declaration snapshot was not current for all changed owners, so no
absence or deduplication conclusion is based on that snapshot. The source
search was bounded to the listed owners and declaration names; it is not a
claim that every related file in the repository was audited line by line.

## Verification record

- `[kernel_verified]` `peirce_five_integer_weight_decomposition` in
  `InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge`.
- Direct Lean file check passed for the theorem before the final filename /
  namespace rename; the source content is unchanged by that rename.
- Locked Lake target build passed for
  `InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonIntegerFiveGradingBridge`
  under Lean `v4.34.1` and the checkout’s pinned Mathlib. The target build
  replayed 3,227 jobs and emitted unrelated existing dependency warnings.
- The earlier axiom inspection of this theorem reported `[propext]` only. A
  final-namespace axiom check is still required before treating that exact
  footprint as final.
- No whole-repository build, full declaration audit, or compilation of the
  pasted candidate modules is claimed.

## Remaining open debt

- Final `#print axioms` against the renamed theorem, plus strict placeholder,
  staged proof-proxy, and semantic-vacuity checks on the new file.
- If the project needs a filtered-ring API, define the filtration using the
  existing grade submodules and prove additive closure, multiplicative
  filtration law, ideal structure, associated graded construction, and any
  desired quotient equivalence. Do not call it a Deligne weight filtration
  before constructing the relevant geometry/cohomology and comparison map.
- If the project needs an actual twistor/contact/Peirce bridge, construct a
  concrete representation or incidence map and prove its compatibility with
  composition, the Klein quadric relation, and contact/Fenchel pairings.
- Any physical readings (horizon, mass, entropy, causal chirality, or “the
  geometry of space”) remain interpretation-only until their carriers and
  observable claims are formalized.

## Projective-information and dilaton claim compilation

The later “Projective-Information Singularity” and “Causal Chain of
Archetypes” submissions were compared against current owners and the cited
modular-function literature. No new Lean module was added: the supported
identities already have owners, while the proposed larger bridges either have
sign/domain errors or require maps and analytic structures that are not
present in the stated snippets.

| ID | Candidate claim | Current owner / evidence | Classification and correction |
|---|---|---|---|
| D1 | Legendre intercept equals a Plücker-minor ratio. | `Geometry.LegendreDuality.projectivePairing_legendreDualHyperplane_primalGraphPoint`; `Canonical.KleinErlangenSphereContactAndBinaryForms.klein_sec9_contact_legendre_unification`; the earlier secant-minor candidate. | `[accepted_limited_scope]` for the affine secant identity when the denominator is nonzero, and `[kernel_verified]` for the existing projective pairing/Fenchel-gap identity. These are related formulas, not yet a theorem identifying the owner’s general convex dual object with a Grassmannian point. For the submitted line covector `[-Φ : η : -1]`, the displayed coordinate ratios are `u₀/u₂ = Φ` and `u₁/u₂ = -η`, not `-Φ` and `η`. With Plücker convention `Xᵢⱼ=vᵢwⱼ-vⱼwᵢ`, the dual line covector is proportional to `(X₁₂,-X₀₂,X₀₁)`; ratios depend on the chosen nonzero chart coordinate and orientation. |
| D2 | The logit is twice rapidity under `p=(1+β)/2`, and evidence combination is Einstein velocity addition. | `Canonical.AmariBinarySimplexBridge.logit_logistic`, `logistic_logit`, `logit_one_sub`; `Canonical.BayesianMoebius.logit_bayesUpdate`; `Physics.AitchisonRapidityApollonian.BinarySimplexPoint.logit_eq_two_rapidity`, `perturb_logit_additive`, `perturb_rapidity_additive`; corresponding real owner in `src/InfoGeometry/Physics/AitchisonJaynesRapidityBridge.lean`. | `[kernel_verified]` for the bounded real logit/rapidity and perturbation identities, including the newly added `normalizedVelocity_perturb_eq_einsteinAdd` transport theorem (the file check passed; see validation record below). It identifies the two algebraic operations under `v=2p-1`; interpreting evidence as physical collinear velocity composition remains a modeling interpretation. The Fisher pullback under `p=(1+tanh φ)/2` is `sech²(φ)dφ²`, not a Minkowski metric. The existing Fisher coefficient owner theorem was corrected to `1/(p(1-p))=4 cosh²(φ)`; its previous reciprocal-cosh statement was false (already contradicted at `p=1/2`). No duplicate logit API was introduced. |
| D3 | The modular lambda function gives an étale logit and additive monodromy coordinate. | NIST DLMF §§[23.15](https://dlmf.nist.gov/23.15), [23.17](https://dlmf.nist.gov/23.17); current repo `Canonical.TypeIIILambdaCore` is a different, operator-theoretic “lambda” owner. | `[countermodel_found]` for the submitted cusp asymptotic sign and the conflation of maps. DLMF fixes `q=e^{iπτ}` and `λ(τ)=16q(1+O(q))`, so near the cusp, on a chosen logarithm branch, `τ=(1/(iπ))Log(λ/16)+o(1)`, equivalently `τ=(i/π)Log(16/λ)+o(1)`. The submitted `+(i/π)Log(λ/16)` has the opposite sign. The invariant λ descends through the level-two modular quotient; the covering/uniformization statement concerns the quotient map and its inverse, not an injective identification of `ℍ` with the punctured sphere. The geometric étale fundamental group over an algebraically closed characteristic-zero field is profinite free of rank two, not an additive translation group. The proposed further identification with Mochizuki’s p-adic log-link has no map or comparison theorem here and remains `[bucket_3_open_debt]`. |
| D4 | `Re(log(s/(1-s)))=0` characterizes the critical line and the dilaton excludes off-line zeta zeros. | `Canonical.CayleyCriticalLineCircleBridge.criticalLine_iff_cayley_unitCircle`, `cayleyToFugacity_normSq_sub_one`; `Canonical.PrimonThermodynamicZetaBridge.criticalLine_iff_logit_unitCircle` (where `logit` is rational fugacity); `Physics.BerryKeatingDilation`. | `[kernel_verified]` for the rational Cayley/unit-circle equivalence, including totalized-division edge handling in its owner. On the domain `s≠0,1`, a branch of `Log(s/(1-s))` has real part `log|s/(1-s)|`; this vanishes iff `|s|=|1-s|`, iff `Re(s)=1/2`. The complex logarithm is multivalued, so reflection identities require a branch/domain or a modulo-`2πi` statement. A separate algebraic reciprocal Cayley variant may be transferred with its own pole hypotheses; do not conflate the two coordinate conventions. The scalar dilation eigenvalue calculation does not refer to a zero of ζ. No map from zeta-zero data to a Peirce operator/state/positive Dirichlet form, or theorem forcing zero dilaton for zeros, was found; the RH conclusion is `[bucket_3_open_debt]`, not kernel verified. |
| D5 | `ω₀-ω₁` is the derivative density of the real logit, and `s↦1-s` swaps the two forms. | Candidate `DilatonPluckerLogEtaleBridge`; `Canonical.AmariBinarySimplexBridge.logit_one_sub`; `Canonical.AitchisonCLRCartanSimplexBridge.weyl_reflection_logit`. | `[accepted_limited_scope]`: as rational differential identities on the punctured line, `ds/s-ds/(s-1)=ds/(s(1-s))` and pullback by `s↦1-s` swaps `ds/s` and `ds/(s-1)`. The coefficient identity alone is not a formalization of an étale map, a Kähler differential pullback, or a Clifford representation. The midpoint logit zero and reflection oddness are already owned for the real binary simplex; no duplicate was added. |
| D6 | `z*= (x∂ₓ-1)y` is the Euler dilaton defect and equals a Plücker ratio. | Existing finite-coordinate contact/Plücker owners above. | `[accepted_limited_scope]`: for differentiable `y`, the Legendre intercept at a tangent with slope `p=y'(x)` is `xy'(x)-y(x)`; the secant analogue uses the chord slope. The supplied Lean theorem only treats affine algebra/secants, not differentiability, a general Legendre transform, or a scale-flow operator. Homogeneity claims need the corresponding differentiability/domain hypotheses. |

### Existing owner map and no-duplication decision

- Real simplex logit, logistic inverse laws, reflection parity and Fisher
  coordinate formulas are already in `Canonical.AmariBinarySimplexBridge`.
- Bayesian log-odds updating is in `Canonical.BayesianMoebius`.
- The complex rational cross-ratio and its critical-line/unit-circle
  equivalence are in `Canonical.PrimonThermodynamicZetaBridge`; the name
  `logit` there denotes `s/(1-s)`, not its complex logarithm.
- Projective Fenchel incidence is in `Geometry.LegendreDuality`; its precise
  pairing theorem is the source-backed general result. The contact owner has
  its own finite-coordinate convention.
- `TypeIIILambdaCore.ModularLambdaLattice` is not the classical elliptic
  modular lambda function `θ₂⁴/θ₃⁴`.

The submitted `DilatonPluckerLogEtaleBridge` is therefore not accepted as a
production module on the strength of its prose or its claimed build. Its
candidate `dilaton_eigenvalue_critical_line_iff` concerns a scalar complex
eigenvalue only; it does not establish a spectral theorem, a zeta-zero
statement, or positivity of any operator quadratic form. Its rational
log-étale coefficient identities are valid targets for the existing rational
function/differential owners if that layer is later requested, but no
duplicate owner was created in this intake.

### Literature and graph/tool provenance

The modular cusp convention and leading term are recorded by NIST DLMF
§§[23.15](https://dlmf.nist.gov/23.15) and
[23.17](https://dlmf.nist.gov/23.17): `q=e^{iπτ}` and
`λ=16q(1-8q+…)`. An introductory étale-fundamental-group source states that
the geometric group of `ℙ¹ \\{0,1,∞}` in characteristic zero is the free
profinite group on two generators; this source is for context, not Lean proof
authority ([lecture notes, §5.4](https://static1.squarespace.com/static/5aff705c5ffd207cc87a512d/t/5cdb4c1e8165f5fff3ac063e/1557875746278/Etale%2BTheory.pdf)).

The local AST/AQL/hash pipeline was used as navigation only. The checked-out
`artifacts/dag/index/meta.json` snapshot predates the current dirty source
state; the observed Arango declaration generation was a narrower imported
root and omitted the three-horizon Peirce owner. Exact structural-v3 hash
candidate groups in the local JSONL snapshot yielded no additional matching
owners for the queried target declarations. A hash-owner-map run could not
complete because an imported external Homotopy-Hypothesis OLean artifact was
missing. No graph refresh, external checkout repair, pin change, or cache
deletion was performed. These observations do not support a repository-wide
uniqueness or absence claim; source searches above were bounded to the named
owner families.

### Theorem contracts left open

1. A general tangent Legendre/Plücker theorem needs a differentiable graph,
   tangent contact data, a nonzero affine chart minor, and a proved map between
   the projective line covector and the existing Fenchel dual hyperplane.
2. A real/complex logit rapidity result is elementary and can reuse the binary
   simplex owner; any metric comparison must state the pullback map and the
   exact metric tensor. Calling the Fisher metric Minkowski is rejected.
3. A classical modular-lambda bridge requires the analytic quotient
   `ℍ/Γ(2)`, branch-controlled cusp expansion, and monodromy action. An étale
   comparison then needs its arithmetic base field and comparison theorem.
4. An RH bridge requires an explicit map from zeta-zero data to the proposed
   operator carrier plus a proved positivity/vanishing implication. The
   supplied scalar eigenvalue calculation does not fill this gap.

## Cotangent Tripod and proposed spectral corollaries

The follow-up claims about the cotangent action, Fisher metric, and stationary
zeta states were checked separately. Their algebraic core is useful, but the
physical and spectral consequences stated in the submission do not follow.

| ID | Atomic claim | Exact disposition |
|---|---|---|
| C1 | Pullback under `f(s)=1-s` swaps `ds/s` and `ds/(s-1)`. | `[accepted_limited_scope]`: the rational differential calculation is correct on the punctured projective line. The displayed coefficient matrix is `X=[[0,1],[1,0]]` in the ordered frame `(ω₀,ω₁)`. A matrix identity is not by itself a qubit Clifford representation: no Hermitian inner product, unitarity, Pauli-group normalization, or representation convention for the contravariant pullback action is supplied. |
| C2 | Pullback under `C(s)=1/(1-s)` has matrix `[[0,-1],[1,-1]]`. | `[accepted_limited_scope]`: `C*ω₀=-ω₁` and `C*ω₁=ω₀-ω₁` follow by rational differentiation where defined. This is the same displayed matrix as `TripodGL2.tripodC`, but equality of matrices alone does not identify the two actions: the coordinate carrier, cotangent frame, pullback order, and basis-change map must be made explicit. The matrices satisfy `X²=I`, `C³=I`, and `XCX=C²`; this yields a finite-dimensional matrix presentation, not yet a cohomology representation theorem. |
| C3 | `(ω₀-ω₁)²` is the Bernoulli Fisher–Rao metric; the rapidity pullback is a hyperbolic metric. | Existing `Physics.AitchisonRapidityApollonian.fisherRao_coefficient_eq_four_mul_cosh_sq` proves `1/(p(1-p))=4 cosh(φ)²`, where `φ=logit(p)/2`; hence `4p(1-p)=sech(φ)²`. | `[countermodel_found]` for equality of the squared logit form and Fisher metric: their coefficients are `1/(p²(1-p)²)` and `1/(p(1-p))`, respectively; `g_FR=p(1-p)dξ²`. Under rapidity `φ`, the Fisher line element is `sech²(φ)dφ²`. This is a valid one-dimensional Riemannian metric formula, but calling it a hyperbolic metric requires a specified comparison; the coefficient alone does not identify the complete hyperbolic line. The rational quadratic differential is not the Fisher metric. |
| C4 | The third puncture `s=∞` is a Bernoulli infinite-surprisal boundary. | `[countermodel_found]` as stated: the real Bernoulli model has parameter domain `(0,1)` and its probability-boundary limits are `0` and `1`. The projective puncture at infinity belongs to the compactified complex curve; it is not an endpoint of that statistical model under the identity parameter map. |
| C5 | Vanishing real part of the dilation eigenvalue forces every zeta zero onto the critical line. | `[bucket_3_open_debt]`: the scalar implication `Re(s-1/2)=0 ↔ Re(s)=1/2` is tautologically correct, but a zero is not shown to be an eigenstate of this operator subject to that condition. The current `Physics.BerryKeatingDilation` owner uses the convention `mellinMultiplier(s)=i(s-1/2)`, for which the multiplier is real on the critical line and equals `-t` at `s=1/2+it`; this differs by a factor of `i` from the proposed `-t d/dt` eigenvalue convention. The convention must be fixed before describing “pure phase,” decay, or dissipation. |
| C6 | Tractor norm preservation rules out off-line stationary zeta resonances. | `[bucket_3_open_debt]`: the located `Conformal.CartanTractorCalculus` owner concerns a finite-dimensional algebraic tractor fiber and its metric/connection identities. No source declaration was found in the bounded search that maps zeta zeros or Mellin eigenstates into that tractor carrier, or derives a spectral exclusion from tractor-norm preservation. Norm compatibility alone would not supply such a spectral theorem. |

### Repository search and non-duplication outcome

The bounded source search covered corresponding owner families in both `lean/`
and `src/`, including `Canonical`, `Geometry`, `Projective`, `Physics`,
`Conformal`, `Analysis`, `CliffordWeyl`, and direct references to the supplied
proposed module names. It found no tracked owners named
`TripodGL2`, `DilatonPluckerLogEtaleBridge`, or
`ArnoldProjectiveLegendreContactBridge`; therefore the supplied modules are
not compiled repository modules on this checkout. It did find the existing
binary-simplex logit/Fisher owners, both rational Cayley critical-line/unit
circle formulations, `Analysis.BipolarLogDifferential` (the branch-aware local
logarithmic derivative), and the Berry–Keating multiplier owner named above.
This is a bounded search, not a proof of global absence.

No new Lean file is justified by these corollaries. Adding a standalone
scalar matrix/Fisher-logit duplicate would violate owner reuse and would not
close the missing analytic maps. A future cotangent module would need to use
the repository's chosen differential-form carrier and prove the pullback
action and composition law there; a future spectral claim would need an
explicit zeta-zero-to-operator map and a theorem that its hypotheses imply the
claimed eigenvalue constraint.

## Einstein-addition and current projective-rapidity submission

The newest submission was checked against both source lanes, not inferred from
the pasted module. `Physics.AitchisonRapidityApollonian` already defines the
open binary simplex, its normalized velocity `v=2p-1`, logit, half-logit
rapidity, Aitchison perturbation, and a Fisher coefficient identity. The
parallel `src/InfoGeometry/Physics/AitchisonJaynesRapidityBridge` has the same
core chart. Its perturbation law multiplies odds, and its rapidity theorem
proves additivity for that explicitly defined operation. These establish the
statistical coordinate and evidence-combination facts in their declared
carriers.

The univariate Einstein law is an exact algebraic compatibility theorem in
`Physics.AitchisonRapidityApollonian.normalizedVelocity_perturb_eq_einsteinAdd`:
for
`v,w∈(-1,1)`, set `v⋆w=(v+w)/(1+vw)`. Then
`(1+v⋆w)/(1-v⋆w)=((1+v)/(1-v))*((1+w)/(1-w))`; applying the real logarithm
gives additive log-odds, and `atanh(v⋆w)=atanh(v)+atanh(w)`. This is the
standard collinear special-relativistic composition law. The physical reading
remains restricted to collinear velocities; the theorem does not express
general three-dimensional velocity composition.

For the Fisher metric, the existing coefficient theorem says
`1/(p(1-p))=sech²(φ)` for `φ=logit(p)/2`. Since
`p=(1+tanh φ)/2`, differentiation gives `dp/dφ=2p(1-p)`, hence the pulled
back line element is `sech²(φ)dφ²`. This metric has finite length to each
endpoint: under `p=sin²(θ/2)`, it is `dθ²` on `0<θ<π`. Thus “the
hyperbolic line with endpoints at infinite rapidity” is not an accurate
metric-space description of this Bernoulli Fisher manifold. Rapidities range
over all reals as a coordinate, but the Fisher distance to the probability
boundary is finite.

The reciprocal Cayley map `(s-1)/s` and the repo's fugacity map `s/(1-s)`
both characterize the same vertical line by unit modulus, with their own
exceptional points; the canonical owner proves the latter through
`criticalLine_iff_cayley_unitCircle`. A unit-circle reparameterization is an
equivalent geometric locus, not information about zeros. The current Clay
Mathematics Institute page continues to list RH among active/unsolved
problems, and its award rules require publication in a qualifying outlet,
two years, and general acceptance before prize consideration. This status
does not alter the codebase result: none of the cited Cayley or rapidity
owners takes a zeta zero as input and proves its real part is `1/2`.

Literature consulted for these boundaries: Tevian Dray's Oregon State
special-relativity text derives Einstein addition from additive rapidities
([velocity addition chapter](https://sites.science.oregonstate.edu/physics/coursewikis/GSR/book/content/vaddition.html)); the
Clay Mathematics Institute lists RH as active and states its review conditions
([Millennium problems](https://www.claymath.org/millennium-problems/),
[prize rules](https://www.claymath.org/millennium-problems/rules/)). These
sources support the background facts only; the Lean declarations above remain
the proof evidence for the repository claims.

### New theorem contract discharged: Aitchison perturbation transports Einstein addition

The theorem `normalizedVelocity_perturb_eq_einsteinAdd` was added to the
existing binary-simplex owner. Its carrier is `BinarySimplexPoint` with
`p∈(0,1)`; its operations are the owner’s normalized velocity and Aitchison
perturbation. The proof uses positivity of the perturbation denominator and
the exact polynomial identity `1+v(p)v(q)=2(pq+(1-p)(1-q))`. It asserts no
physical interpretation. Additive rapidity for this operation is already
proved by `perturb_rapidity_additive`.

The submitted Fisher coefficient statement `1/(p(1-p))=1/cosh²(φ)` was false:
at the midpoint its two sides are `4` and `1`. The existing theorem in the
same owner was repaired to the valid identity
`1/(p(1-p))=4 cosh²(φ)`. Its proof now checks the positive odds ratio, the
positive square root, and the probability-boundary denominators explicitly.
The prose above consequently uses the correct Fisher metric coefficient.

The signed Voronoi identity and sign trichotomy were added to the existing
`Canonical.CayleyCriticalLineCircleBridge` owner and checked independently.
They do not imply anything about zeta-zero locations, so the submitted
`VoronoiCriticalLineBridge` is represented by these owner lemmas rather than
by a duplicate module.

## Historical and epistemic claims in the “five blind spots” narrative

| Claim | Classification | What the evidence establishes |
|---|---|---|
| Logit and rapidity coordinates are related by `logit(p)=2 atanh(2p-1)`. | `[kernel_verified_limited_scope]` | Existing binary-simplex owners establish the coordinate equality. The new `normalizedVelocity_perturb_eq_einsteinAdd` proves the perturbation/Einstein-addition operation identity. This is an algebraic overlap; it does not show that all six named fields use “the exact same underlying structure” or that historical communities overlooked it. |
| The Cayley coordinate maps `Re(s)=1/2` to the unit circle. | `[kernel_verified_limited_scope]` | `CayleyCriticalLineCircleBridge.criticalLine_iff_cayley_unitCircle` proves the squared-modulus equivalence for `s/(1-s)` with totalized division handled. The reciprocal map `(s-1)/s` gives the same unit-modulus locus when `s≠0`. The map is not an isometry for Euclidean arclength: for `s=1/2+it`, its derivative has modulus `1/(1/4+t²)`, which varies with `t`. Replace “wraps isometrically” with “maps the line onto the unit circle.” |
| The critical line is the Euclidean equidistance locus from `0` and `1`. | `[accepted_limited_scope]` | `|s|²=|1-s|²` iff `Re(s)=1/2`. This is the perpendicular bisector of the two points in the Euclidean plane. Calling it a “Dirichlet Voronoi boundary” needs a specified site set and Voronoi convention; it is not a statement about zeta zeros. |
| The signed Voronoi potential is the dilaton coordinate. | `[kernel_verified_limited_scope]` | Added to `Canonical.CayleyCriticalLineCircleBridge`: `(normSq s - normSq (1-s))/2 = s.re - 1/2`, together with the equality/strict-sign trichotomy. This identifies a Euclidean signed-distance potential with scalar displacement; “dilaton” is an interpretation unless an operator model is supplied. |
| The two points `0` and `1` are the two analytic sources of all zeta structure; `Re(s)>1/2` is the Euler-product basin. | `[countermodel_found]` | The geometric bisector calculation does not establish an analytic “source” interpretation. The ordinary Dirichlet series and Euler product for ζ converge absolutely only for `Re(s)>1`; `1/2<Re(s)≤1` is not an Euler-product convergence region. The critical strip's zeros are not classified by which point is Euclidean-nearest. |
| The Cayley map is an isometric map of the critical line to the unit circle. | `[countermodel_found]` | The existing theorem proves the unit-modulus locus, not isometry. A Möbius map does not preserve Euclidean arclength; its derivative modulus along the line varies. |
| Arnold treats Legendre transform as contact geometry. | `[literature_supported]` | Appendix 4 explicitly defines the Legendre involution on contact coordinates, states it carries contact structures, and distinguishes its projection from the function Legendre transform; convexity makes the projected set a graph. This supports the geometric account, but not the attributed “bitter lament” or the assertion that the ordinary transform was stripped of geometric meaning everywhere. |
| A mid-century “Bourbaki purge” caused the cross-disciplinary identities to be forgotten. | `[unsupported_historical_causality]` | No primary historical evidence was found for this single-cause narrative. The history of projective geometry and mathematics education is more varied than this binary account. Present this as an author’s hypothesis only if separately sourced; it is not a mathematical consequence or Lean theorem. |
| The identities remained disconnected for over a century because of disciplinary silos or a “too simple to be deep” bias. | `[not_established]` | These are broad negative and causal claims about the literature and research communities. A handful of algebraic identities cannot establish that nobody connected them, or why. Evidence would require a documented, bounded historiographic survey. |
| Operator rings make these analogies rigid and eliminate scalar foundations. | `[rejected_as_stated]` | A chosen representation can connect scalar and operator models, but a ring does not identify probability, velocity, zeta parameters, and projectors automatically. The repo policy requires explicit maps and compatibility theorems. “There are no scalars” conflicts with the scalar fields and scalar subalgebras used by operator algebras. |
| Lean has no interpretive bias and proves the narrative once names are formalized. | `[rejected_as_stated]` | Lean’s kernel checks a proof term against its declared proposition and axioms. It does not validate a docstring, historical account, physical interpretation, adequacy of the encoding, or a missing bridge theorem. `#print axioms`, statement review, and validation coverage are separate evidence. |
| The circle equivalence proves RH. | `[false_implication]` | The circle equivalence is pointwise geometry for every complex `s`; it has no zeta-zero hypothesis. The additional statement “every nontrivial zero maps to the circle” is equivalent to RH and remains a separate obligation. The Clay Mathematics Institute currently lists RH among its active/unsolved Millennium problems and requires publication, two years, and general acceptance before prize consideration. |

The safe synthesis is therefore: several independently useful coordinate
identities can be connected by explicit maps, and some of those maps now have
Lean owners. This does not establish a unified ontology, a causal history of
why the identities were not combined earlier, or an RH proof.

Literature checked for this section: Arnold, *Mathematical Methods of
Classical Mechanics*, Appendix 4, “Contact structures” (the source text
defines the contact Legendre involution and its relation to convex function
Legendre transforms; [Springer edition record](https://link.springer.com/book/10.1007/978-1-4757-2063-1)); the Stanford Encyclopedia of Philosophy’s
survey of nineteenth-century geometry (projective geometry’s historical
prominence is described, without supporting a single “purge” account;
[entry](https://plato.stanford.edu/entries/geometry-19th/)); and the Clay
Mathematics Institute’s current [Millennium problem list](https://www.claymath.org/millennium-problems/)
and [review rules](https://www.claymath.org/millennium-problems/rules/).

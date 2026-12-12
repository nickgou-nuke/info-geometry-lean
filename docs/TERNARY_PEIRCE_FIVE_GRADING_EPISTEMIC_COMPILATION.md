# Ternary Peirce and five-grading: epistemic compilation

## Scope and source basis

This record normalizes the proposed ternary resolution into the existing
noncommutative Lean owners. The carrier for the algebraic core is an
associative unital ring `B` with multiplication in its given order. The
projectors are `P1`, `P2`, and the complementary waist
`P0 = 1 - P1 - P2`; no commutativity of `B` is assumed.

The compiled source owners are:

- `InfoGeometry.OperatorAlgebra.PeirceSpine.ThreeHorizonHodgeDecompositionPoset`
  for the complementary idempotent, nine Peirce corners, grouped sectors,
  corner Weyl weights, and waist-step identities;
- `InfoGeometry.Core.TripotentIntegerGrading` and its imported tripotent
  eigenspace owners for the native `adGrade`, its five-grade internal direct
  sum, and multiplication/bracket grade addition;
- `InfoGeometry.GrandUnification.HodgeCartanTrifactor` for a finite
  label-level Hodge/trifactor correspondence. Its own module documentation
  explicitly says it does not construct a differential complex or identify
  the sectors with analytic differential forms.

The integration added to the three-horizon owner is
`H_weyl_tripotent`: under the existing two orthogonal idempotent hypotheses,
`H_weyl P1 P2 = P1 - P2` satisfies `H^3 = H`. Consequently the existing native
tripotent grading applies to this actual noncommutative operator. The existing
`peirce_corner_weyl_weights` supplies the corner eigenvalue equations, and
`fiveGradeRange_eq_eigenspace` identifies those weights with native grades.

## Exact algebraic content

For `P1²=P1`, `P2²=P2`, `P1P2=P2P1=0`, the existing theorem
`peirce_complement_triad` proves that `P0=1-P1-P2` is idempotent, orthogonal to
both boundary idempotents on both sides, and `P1+P0+P2=1`. The owner proves
reconstruction by all nine corners `Pi * X * Pj` and by the three coarse
sectors (degree zero, positive, negative).

The finer five components are exactly:

| Integer grade | Peirce component |
|---:|---|
| `2` | `P1 * X * P2` |
| `1` | `P1 * X * P0 + P0 * X * P2` |
| `0` | `P1 * X * P1 + P0 * X * P0 + P2 * X * P2` |
| `-1` | `P0 * X * P1 + P2 * X * P0` |
| `-2` | `P2 * X * P1` |

For `H=P1-P2`, the owner proves the displayed corners have respective
commutator weights `2, 1, 0, -1, -2`. The newly proved identity `H^3=H`
connects these equations to the native integer eigenspaces. Existing
`Core.TripotentIntegerGrading` proves that the five eigenspaces form an
internal direct sum of the whole real algebra and that multiplication and
brackets add integer grades. The real-algebra assumption belongs to this
native eigenspace layer; the Peirce corner reconstruction itself remains over
an arbitrary associative ring.

The exact grade-one commutator identity is owned as
`peirce_two_path_commutator_determinant`: the commutator is the signed
difference of the two ordered paths through `P0`, and is supported in the
`(1,2)` corner. Grade containment does not imply the commutator is nonzero.
The “noncommutative defect” may vanish through commutativity or cancellation.

## Claims that are analogies or require further structure

The following interpretations do not follow from the ring theorems above:

- **Tomita/holographic identification.** The ring hypotheses do not construct
  a von Neumann algebra, a cyclic separating vector, modular conjugation `J`,
  an algebra commutant, or a map identifying `P1`, `P2`, and `P0` with those
  objects. The existing Tomita owners must supply those data and compatibility
  equations before this Peirce theorem can be specialized to them.
- **Analytic Hodge decomposition.** The exact/coexact/harmonic labels here
  denote algebraic Peirce sectors. They are not `im d`, `im δ`, and `ker Δ`.
  A genuine Hodge theorem needs a specified complex, inner product, adjoint,
  Laplacian, domain/closed-range conditions, and (for formulas using a Green
  operator) an inverse on the orthogonal complement of the harmonic kernel.
  Also, the exterior derivative satisfies `d²=0`; curvature belongs to a
  covariant derivative or a separately defined deformation, not to `d²`.
- **Positive transfer energy.** `-[H,X]^2` is an algebraic expression. Its
  positivity requires a star operation, compatibility assumptions such as
  `P1* = P1` and `X* = X`, and an appropriate positive functional or ordered
  operator structure. No order or positivity is supplied by `[Ring B]` alone.
- **Parabolic/contact/TKK claims.** A five-graded Lie algebra follows from
  the native graded-algebra and bracket results, but contact nondegeneracy,
  a Heisenberg center, a parabolic identification, or a TKK/Kantor
  realization needs extra bracket, triple-product, and nondegeneracy data.
  The independent TKK owners do not make these identifications automatic.
- **Recursive/fractal refinement.** To refine `P0`, one must supply three
  idempotents in the corner algebra `P0 * B * P0` whose sum is the corner
  identity `P0`, plus compatibility with the ambient multiplication. No
  universal self-similar refinement follows from `P1+P0+P2=1`.
- **Physical/numerical identifications.** The fractions `1/19, 5/19, 13/19`
  sum to one arithmetically, but their proposed cosmological meaning is not a
  theorem of these owners. Likewise, primitive idempotents in an Albert
  algebra, particle-generation assignments, horizon entropy, mass, or
  baryonic fractions require explicit carriers and maps not present in this
  algebraic implication.
- **“Alien copies” and IUT.** The corner products vanish by orthogonality,
  but this does not construct an IUT theta-link, prove an arithmetic height
  inequality, or resolve the Scholze–Stix discussion. Those identifications
  remain analogy only.

## Follow-up intake: additive defect and IUT comparison

The proposed additive defect
`δ_f(a,b) = f (a + b) - f a - f b` is already formalized in
`InfoGeometry.Canonical.MultiplicativeToAdditiveBridge.AdditiveMapDefect` as
`mapAddDefect`. Its owner proves the associativity cocycle identity for every
function between rings, characterizes pointwise vanishing as additivity, proves
that ring equivalences have zero defect, and proves left/right scaling laws for
multiplicative maps without commutativity assumptions. These are the appropriate
owners to reuse; a second `linkAddDefect` definition would duplicate the API.
The cocycle identity alone does not produce a nonzero defect, a log-volume
estimate, or an arithmetic transfer theorem.

The supplied IUT narrative goes beyond both Lean owners and the cited literature.
The equation for a ring equivalence is an elementary consequence of its
additivity, but it does not imply that every height or volume attached to
different objects is identical. Conversely, noncommutative Peirce corners are
subsets of one associative ring; their mutual annihilation does not make them
copies of arithmetic structures, furnish a multiplicative-only map between
them, or transport an inequality. Therefore the phrase “resolution of the
Scholze–Stix impasse” is not supported by the formalization. The defensible
description is an algebraic Peirce model that may serve as an analogy, pending
an explicit carrier map and a theorem relating its observables to the relevant
arithmetic quantities.

The literature search was used as context only. Alexandria retrieval on
associative Peirce decomposition returned McCrimmon, *A Taste of Jordan
Algebras*, §8.3, pp. 268–269, which states the standard four-corner
decomposition for an idempotent in an associative algebra. The Hodge search
returned the standard analytic setting in which exact/coexact/harmonic sectors
are attached to a differential complex and Hodge Laplacian; this is a different
construction from the present ring-corner decomposition. Both retrievals were
from Alexandria's `retrieval_context_only` lane and were checked against the
Lean owner boundaries above.

For the historical IUT claim, Scholze and Stix's primary report locates their
objection at the deduction of the final inequality from IUT III, Corollary
3.12, and Mochizuki's primary response explains that IUT's logical structure
does not proceed by concatenating ordinary intermediate inequalities. These
sources document a substantive disagreement; neither is a Lean theorem about
Peirce rings. A separate 2024 paper by Kirti Joshi presents an alternative
arithmetic Teichmüller-space construction and claims a proof of Corollary 3.12.
This compilation neither settles that dispute nor formalizes any of those
arithmetic constructions.

References consulted:

- Peter Scholze and Jakob Stix, [*Why abc is still a conjecture*](https://www.math.uni-bonn.de/people/scholze/WhyABCisStillaConjecture.pdf).
- Shinichi Mochizuki, [*The essential logical structure of inter-universal Teichmüller theory*](https://www.kurims.kyoto-u.ac.jp/~motizuki/Essential%20Logical%20Structure%20of%20Inter-universal%20Teichmuller%20Theory.pdf).
- Kirti Joshi, [*Construction of Arithmetic Teichmüller Spaces III: A “Rosetta Stone” and a proof of Mochizuki’s Corollary 3.12*](https://arxiv.org/abs/2401.13508).
- Kevin McCrimmon, *A Taste of Jordan Algebras*, §8.3, pp. 268–269 (Alexandria PDF corpus result; retrieval context only).

## Status

- **BUCKET 1 — theorem-backed:** complementary orthogonal triad, nine-corner
  reconstruction, corner weights, `H_weyl_tripotent`, and the native
  tripotent five-grade direct sum and grade closure, each in the owner scope
  stated above.
- **BUCKET 2 — conditional:** trace vanishings require a cyclic trace;
  positivity requires star/order/state hypotheses; specialized modular or
  geometric interpretations require their explicit representation maps.
- **BUCKET 3 — open/documentation-only:** analytic Hodge identification,
  Tomita/horizon identification, physical assignments, recursive universal
  self-similarity, and TKK/contact identifications from this particular
  ternary Peirce data; the proposed Peirce-to-IUT arithmetic transfer and any
  resolution of the Scholze–Stix dispute.

The targeted Lake build checks the three-horizon owner and its dependencies.
It is not a full repository build, a proof of the analogies above, or a
warnings-as-errors audit of the broader dependency graph.

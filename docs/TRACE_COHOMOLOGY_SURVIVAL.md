# Trace detection and survival in cohomology

This entry point records three distinct statements on the actual repository
carriers. A nonzero algebra element, a nonzero scalar readout, and a nonzero
cohomology class are different claims.

## Zorn trace and chiral detection

`InfoGeometry.Algebra.ZornVectorMatrix` retains the explicit nonassociative
Zorn product. The existing `trace_associator` and `trace_commutatorJacobiator`
prove reduced-trace cancellation. New theorems identify the coordinate readout
`X.a - X.b` with a reduced trace after insertion of `diagonal 1 (-1)` and
compute its failure of ordinary cyclicity on the actual products `U i * V i`
and `V i * U i`.

For upper-sector vectors `u`, `v`, `w`, write
`d = ZornVec3.dot u (ZornVec3.cross v w)`. The owner proves:

- `associator_upper_eq_diagonal`: the associator is `diagonal (-d) d`.
- `associator_upper_eq_zero_iff`: it is zero exactly when `d = 0`, over any
  commutative ring.
- `chiral_readout_associator_upper`: the chiral readout is `-2*d`.
- `norm_associator_upper`: its quadratic norm is `-d^2`.
- `trace_pairing_associator_upper`: pairing with the conjugated chiral diagonal
  gives `2*d`.

Nonvanishing of the chiral readout requires the stated no-zero-divisor and
characteristic hypotheses. The real coordinate-basis witness has determinant
one, zero reduced trace, chiral readout `-2`, norm `-1`, and a nonzero
associator. The existing right-nested Jacobiator convention gives a positive
chiral readout of `12` on the ordered upper basis triple.

These are algebraic readouts. This owner does not assert that the chiral
readout is an ordinary cyclic trace or a cohomology class.

## The graded associator in native group cohomology

`InfoGeometry.Algebra.Zorn.CochainTwistGroupCohomology` imports the existing
native matrix/Zorn homogeneous multiplication comparison and Mathlib's native
inhomogeneous group-cochain complex.

The representation is

```lean
Rep.trivial ℤ (Multiplicative G) (Additive Rˣ)
```

for an additive abelian group `G` and commutative ring `R`. The full unit-valued
coefficient is preserved: there is no logarithm, scalar approximation, or
replacement quotient. Mathlib's degree-two differential has the inverse of
the repository's associator convention, so `inverseBinaryCochain F` is the
explicit primitive. `d_inverseBinaryCochain_apply` and
`associatorCocycle_apply` prove compatibility with the actual coefficient at
every triple before taking its class.

`associator_class_eq_zero` proves that this cocycle maps to zero under the
actual `groupCohomology.π` in degree three. Its native Zorn specialization
simultaneously establishes:

- `nativeAssociatorCocycle_basis`: coefficient `-1` at the standard grade triple;
- `nativeAssociatorCocycle_ne_zero`: the cocycle itself is nonzero;
- `nativeAssociator_class_eq_zero`: its class in ordinary group cohomology is zero.

Thus pointwise nontriviality and the pentagon equation do not imply a nonzero
ordinary group-cohomology class. The explicit two-cochain supplies a boundary.
This does not make the fixed original Zorn multiplication associative and does
not determine a class in a different restricted or relative complex.

## A positive criterion through actual cohomology quotients

`InfoGeometry.OperatorAlgebra.FiniteParityHopfTrace` already proves equality
of the supertrace of a finite-dimensional two-periodic chain endomorphism
with the supertrace of its induced cohomology maps. The added theorem
`exists_cohomology_image_ne_zero_of_carrierSupertrace_ne_zero` turns a nonzero
carrier supertrace into an actual nonzero image in at least one of the native
quotients `ker dPlus / boundaries` or `ker dMinus / boundaries`.

The input is an actual chain endomorphism `Hom C C`. The theorem does not
supply a complex for an arbitrary Zorn element or a chain-map certificate for
an arbitrary scalar readout. It proves an existential result in one parity,
not survival of a designated class or survival in both parities.

## Relation to the compression construction

Draft PR #500 separately constructs a finite-rank operator trace, the
projector-compression Lie two-cocycle, finite-polarization exactness, and its
explicit nonzero Witt/Virasoro specialization. This main-based PR neither
imports nor duplicates that unmerged dependency. The trace ideal,
trivial-coefficient Lie H², and the group H³ used here are distinct typed
constructions.

A finite-rank polarization primitive in Lie H² is not a proof that a bundle
characteristic class vanishes. No Hopf-bundle characteristic class,
Stora-Zumino descent, nonzero chiral-Zorn anomaly class, or physical anomaly is
claimed by these additions.

## Verification record

The PR description records the exact native-check and publication-gate
outcomes for its commit. Source review, successful native compilation, axiom
auditing, and the canonical publication gate are separate evidence. Historical
or incomplete runs are not successful proof checks.

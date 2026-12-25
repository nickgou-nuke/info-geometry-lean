# Chiral and Plücker formalization

## Scope and order of construction

The source was the supplied text dated 2026-12-25. Its recurring structures were
organized in the following dependency order. The order describes the construction
of proofs. It does not assert a physical causal relation between the structures.

| Structure | Lean owner | Established result |
| --- | --- | --- |
| Exterior basis | Exterior16 | Sixteen masks, grade counts 1,4,6,4,1, creation/contraction CAR |
| Parity and Dirac | Exterior16, ChiralBlocks | Parity involution, anticommutation, square and off-diagonal blocks |
| Euclidean duality | ExteriorHodge, EuclideanKlein | Hodge square on pure grades, bivector projections and norm difference |
| Common coordinates | CoordinateBridge | Embedding intertwines the two stars and inner products, wedge-square identity |
| Plücker exchange | Plabic | Minors satisfy the relation, twisted cyclic action and fourfold identity |
| Coordinate mutation | Plabic | Exchange relation on its nonzero-denominator chart, involution on the stated domain |
| Square move | Plabic | Positive moves are inverse and preserve the specified product |
| Split metric | SplitGeometry | Linear right flip preserves the split norm, affine glide squares to translation |
| Tripotent | Peirce | Five eigengrades of the commutator and reconstruction of the matrix |
| Positive anticommutator | SplitGeometry | Hermiticity, norm-square identity, joint-kernel criterion and nilpotent square |

The common coordinate bridge is an actual equality of maps on bivectors.
The other connections are separate algebraic statements with their own hypotheses.
The files do not construct a global physical model.

## Conventions and corrections

* The bivector order is 01, 02, 03, 12, 13, 23. The Euclidean Hodge star sends
  these coordinates to (p23, -p13, p12, p03, -p02, p01). Its square is +1
  on bivectors. On pure degree k the square is (-1)^(k(4-k)).
* The parity operator on the full exterior carrier differs from Hodge star.
  The source proves a concrete inequality using the vacuum and top-degree mask.
  No Wigner SU(4) action or spin/isospin identification is established here.
* The Klein quadratic is p01 p23 - p02 p13 + p03 p12. Decomposable
  coordinates satisfy it and balance the two Euclidean dual norms. The zero
  vector also satisfies it. Projective planes require nonzero coordinates.
  No projective converse is claimed in this package.
* A cyclic step scales the quadratic by epsilon. The fourfold action is the
  identity under epsilon squared = 1. This is a coordinate action, with no
  global network holonomy or geometric crosscap construction assumed.
* The exchange that replaces p02 while fixing p13 divides by p13.
  The source's alternative division by p02 is retained as clusterMutate
  together with its actual identity, which inserts the result into the 13 slot.
  The corrected mutate02 has explicit nonzero hypotheses.
* An affine glide need not preserve the split norm. A counterexample is
  included. The linear right flip does preserve it, and the affine glide
  squares to translation by twice the left displacement.
* The Peirce result concerns complex matrices with J cubed = J. It does
  not impose a particular split signature or claim a superalgebra.
* The positive operator is half of QQ† + Q†Q. Its expectation is half
  the sum of the two squared norms. The square identity for Q + Q† needs Q² = 0.

## Repository integration and verification

The files target the repository's pinned Lean 4.34.1 and Mathlib revision
d13f23b723b8a846827a245b89c10fc7d3f11612. The supplied text named
4.36.0. The repository version was used for integration.

The new sources import the existing repository owner
InfoGeometry.Projective.Quadrics.PluckerKlein, which imports
InfoGeometry.Algebra.FiniteSpinAlgebra. These existing files are not included
in the patch. The check script compiles these two owners before the new
modules. Run scripts/check-chiral-plabic.sh in the repository's Lake environment,
for example with `lake env bash scripts/check-chiral-plabic.sh`.

All new modules were compiled individually with the pinned compiler and
Mathlib, using the repository owner sources. The audit prints the axioms of
all 43 new theorems. Only propext, Classical.choice and Quot.sound appeared.
The complete repository build and remote CI were not run.

The patch adds only the new modules, audit script, check script and this ledger.

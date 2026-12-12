# Peirce corners and IUT: epistemic boundary

This note records what the current Lean owners prove about Peirce decompositions
and what would still be required to connect those results to Inter-universal
Teichmüller theory (IUT). It does not assert a resolution of the Scholze–Stix
critique or a consequence for the abc conjecture.

## Source-grounded Lean claims

For an associative ring with complementary idempotents, the repository's
`IdempotentProjector` owner proves the four-corner decomposition and the
annihilation of opposite diagonal corners. The `DeWittPeirceSuperalgebra`
owner proves body/soul decomposition and multiplication rules, identifies the
Peirce commutator as soul, and proves that its square and powers have the
corresponding Peirce grades. These are identities in the declared ring
carriers; they do not require a commutative or diagonal operator model.

The same owner now also contains ring-hom transport lemmas for body and soul,
commutator powers, and invariant readout moments. They assume a ring homomorphism
preserving the source and target left idempotents; moment conservation further
assumes that the selected readout is invariant. The existing
`KleinRealOperatorDescent` result uses the power-transport lemma for its
modular-time evolution. These statements establish transport of Peirce data
under the specified algebra map, not arithmetic transport between IUT theaters.

The `DefectiveMultiplicativeToAdditiveBridge` owner also proves
`additiveDefect_cocycle`: its linearized multiplicative-descent defect
satisfies the normalized 2-cocycle identity, assuming cancellation in the
additive target. This follows from the owner's defect law and associativity of
the source monoid. It is not the defect of an IUT Θ-link and does not supply a
height comparison. For an arbitrary map between additive groups, the elementary
defect `f(a+b)-f(a)-f(b)` satisfies the same identity without any
multiplicativity hypothesis; as a group-cohomological cochain defect it is a
coboundary. The identity alone therefore carries no IUT-specific content.

The square identity is not by itself a positivity theorem. In a star algebra,
the identity `-[P,x]^2 = [P,x]†[P,x]` additionally requires self-adjointness of
the idempotent and observable. A nonnegative scalar expectation additionally
requires a positive functional. The ring-only corner theorem supplies neither
order nor positivity data.

## IUT literature boundary

Mochizuki's published description of IUT IV uses log-theta lattices and
distinguishes its horizontal links from ring or scheme-theoretic maps. The
Scholze–Stix report raises a specific objection about the quantitative
inference to IUT III, Corollary 3.12; it is not a general theorem that every
non-ring map creates arithmetic distortion. A current Project LANA formalization
records a Corollary 3.12 variant as an unproved proposition, deliberately left
without proof. This supports classifying that implication as an open
formalization target, not as a result of the Peirce or defect-cocycle lemmas.
Neither the controversy nor the abc conjecture is settled here.

The proposed “tautology horn” also overstates what follows from a ring
isomorphism: the isomorphism preserves addition, but equality of separately
chosen heights, metrics, or log-volumes requires their definitions to be
transport-compatible. Conversely, the Peirce corner identities do not give a
comparison map between corner-valued arithmetic invariants.

Strict positivity must also be qualified. The ring identity for `-[P,x]^2`
has no order by itself. In a star algebra with self-adjoint `P` and `x`, it is
a sum of `a†a` terms, so a positive functional gives a nonnegative value.
Strictly positive expectation requires a faithful positive functional (and an
appropriate operator-algebra setting); nonzero `P*x*Q` alone does not ensure a
nonzero square in an arbitrary ring.

The repository search for IUT/Mochizuki/Scholze terms in `lean/InfoGeometry`
and `docs` found no owner defining an IUT Θ-link, an arithmetic height or
log-volume comparison along such a link, or a theorem relating those data to a
Peirce commutator. A genuine bridge would need to define those carriers and
maps, prove the relevant compatibility and comparison estimates, and identify
the exact arithmetic conclusion. Until then, “alien copies,” “throat,” and
“distortion” are analogies for the Peirce corners and commutator defect, not
formal identifications with IUT objects.

## Literature consulted

- Shinichi Mochizuki, *Inter-universal Teichmüller Theory IV: Log-volume
  Computations and Set-theoretic Foundations*, [PRIMS article
  page](https://ems.press/journals/prims/articles/14297158).
- Peter Scholze and Jakob Stix, *Why abc is still a conjecture*,
  [authors' report (Bonn)](https://www.math.uni-bonn.de/people/scholze/Whyabc.pdf).
- Project LANA, [current IUT formalization status](https://github.com/lana-agents/iut/blob/main/README.md),
  including the unproved Corollary 3.12 variant.

The Alexandria PDF retrieval was useful for locating standard Peirce-decomposition
references, but its IUT-specific results were false positives. It is navigation
evidence only and is not used to support the literature statements above.

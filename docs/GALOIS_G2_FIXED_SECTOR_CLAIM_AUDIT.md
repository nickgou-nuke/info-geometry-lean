# Galois–Zorn fixed-sector claims: corrected scope

This note separates statements supported by the repository's owner definitions
from consequences that need extra hypotheses or new formal work. The owner is
`lean/InfoGeometry/Canonical/AlbertCayleyDickson.lean`, in
`InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion`. Its `OpZornMatrix`
product uses `OpVec3.skewCross` (including the contact form) and has minus signs
in the two diagonal contractions. A textbook Zorn product must not silently be
substituted for it.

## Corrected claims

| Claim | Supported statement | Boundary |
|---|---|---|
| Sign symmetries | The owner-defined `zornKleinX/Y/Z` and triality maps satisfy the identities explicitly proved in the owner file. | A faithful copy of `A₄` over every ring is false: in characteristic two the sign maps can collapse. Do not infer a universal group embedding from pointwise identities alone. |
| Fixed sectors | The owner proves closure/associativity results for its named axis quaternion sectors and triality singlet sector. | “Every proper subgroup fixed locus is associative” is not established. Nor is an exact coordinate description of a fixed locus valid without torsion hypotheses; for `zornKleinX`, the negated coordinates can be nonzero 2-torsion. |
| Axis matrix model | The x-axis sector has the sign-correct encoding `(a,v,w,b) ↦ !![a, -v; w, b]`; its product agrees with ordinary `M₂(A)` multiplication. | The plus-sign encoding is incompatible with the owner's product. An isomorphism claim should include both inverse maps and their multiplicativity. |
| Unnormalised traces | `Πx + Πy + Πz - ΠV₄ = 2 • X` (additively, `X + X`) is an integral identity. Each `Πi` lands in the corresponding fixed locus. | These maps are not generally idempotent projectors. Dividing by 2 or 4 requires invertibility and does not follow over arbitrary characteristic. Pairwise intersection and amalgamated-sum claims need separate proofs and hypotheses. |
| Associator and Lie bracket | On a sector proved associative and closed under multiplication, the commutator is a Lie bracket and its inner maps obey Leibniz. | These statements do not transfer to the full non-associative carrier. Prove them from sector closure/associativity, not from an unqualified “Galois restoration” slogan. |
| Representation / GNS | An associative matrix-ring model may support algebraic modules once the ring isomorphism is established. | Hilbert-space GNS requires involution, positivity, a positive functional/state, and completion hypotheses; `[Ring A]` supplies none of these. |
| K-theory | A selected algebraic or operator K-theory can be considered after fixing its category and proving the relevant ring/algebra equivalence. | Morita invariance and triality action are not consequences of the current fixed-sector theorem packet. |
| Continuous symmetries | Coordinate-mixing transformations require their own preservation proof for the actual `skewCross`/contact product. | The claim that precisely `A₄` survives, or that all continuous `SL₃` transformations fail, is not established by the cited owner theorems. |
| Grading and nilpotence | Use the owner’s five-grading and contact-coordinate hypotheses exactly as stated. | Do not infer a global KKT Lie algebra, a full three-grading, or vanishing of all cross-grade products from a sector associativity result. |

## Causal dependency order

1. The base ring and the owner `OpVec3` operations (`dot`, `skewCross`,
   contact form, left/right scaling).
2. The owner `OpZornMatrix` carrier and multiplication.
3. Verified sign/triality identities and the owner’s five-grading laws.
4. Fixed-sector closure and associativity, with characteristic/torsion
   conditions stated where exact fixed-locus descriptions are used.
5. Sector matrix models, commutator Lie structure, or unnormalised trace
   identities, each proved from the preceding concrete structure.
6. Downstream representation theory, GNS, K-theory, or gauge interpretations
   only after their additional algebraic/analytic hypotheses are supplied.

This is a dependency order, not a claim that every item in the last step is
already formalized.

## Formalization status

`lean/InfoGeometry/Canonical/GaloisG2FixedSectorConsequences.lean` is a small
owner-based bridge for the unnormalised reconstruction, the characteristic
condition on the `zornKleinX` fixed locus, the sign-correct x-axis matrix
encoding, and reuse of the owner associativity theorem. It does not formalize
GNS, K-theory, a classification of all automorphisms, or a subgroup/fixed-point
Galois correspondence. Its status is “kernel-checked” only after the locked
target build and the repository's required proof audits pass.

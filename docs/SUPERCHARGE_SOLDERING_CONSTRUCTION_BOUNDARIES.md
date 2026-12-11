# Item 5: exact supercharge construction boundaries

Source audit of `nickgou-nuke/info-geometry-lean` at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. No compilation or owner mutation
was performed. The conclusions below distinguish the existing interface
from additional grading or representation claims.

## 1. The existing socket is not intrinsically inconsistent

[`SuperTKKConformalClosure.lean`](../lean/InfoGeometry/OperatorAlgebra/SuperTKKConformalClosure.lean),
lines 206–286, explicitly uses a five-graded **even** Lie algebra `L` and a
separate module `Odd`. Its fields provide a symmetric bilinear map
`Odd →ₗ[ℝ] Odd →ₗ[ℝ] L`, three grade inclusions, and three surjectivity
statements. The integer label `gNegOne` does not itself mean super-odd.

The socket does not provide an associative representation of either
carrier, equality with an actual operator anticommutator, an action of
`L` on `Odd`, odd integer weights, or the even–odd Jacobi identities.
Consequently inhabiting this socket alone does not construct a represented
five-graded Lie superalgebra or a spacetime translation action.

[`SuperTKKSuperchargeBridge.lean`](../lean/InfoGeometry/Canonical/SuperTKKSuperchargeBridge.lean),
lines 53–85, assumes the same substantial inclusion and surjectivity fields.
Its adapter at lines 93–114 copies these fields into `SuperchargeSquareRoot`;
it does not derive them from the chiral Zorn product.

## 2. The parity obstruction is conditional and exact

Let `A` be a real associative algebra with a parity automorphism `alpha`.
If `alpha Q = -Q` and `alpha R = -R`, then

\[
\alpha(QR+RQ)=QR+RQ.
\]

Thus an odd–odd anticommutator is even. If the proposed target identifies
every element of `G.gNegOne` with an **odd** element of the same represented
algebra, any mixed anticommutator in that target is both even and odd and
hence zero. With an injective target representation and the socket's mixed
surjectivity, this proves `G.gNegOne = ⊥`.

The corrected obstruction contract therefore needs all of: actual oddness
of the represented charges, compatibility of the readout with their actual
anticommutator, injectivity of the target representation, and oddness of
the represented translation grade. These assumptions cannot be omitted.

This issue applies to an attempted identification with the native Cl55
occupation/chirality grading: its creation/annihilation generators of
weights `±1` are odd, whereas their quadratic and mixed products are even.
See [`Cl55FiveGradeSuperParityBridge.lean`](../lean/InfoGeometry/Canonical/Cl55FiveGradeSuperParityBridge.lean),
lines 36–101 and 142–180. The same parity distinction is proved for the
actual master CAR charges in
[`RealChiralSuperchargeBridge.lean`](../lean/InfoGeometry/Synthesis/RealChiralSuperchargeBridge.lean),
lines 497–535.

## 3. A separate integer-weight obstruction

Suppose one additionally demands a genuine additive integer grading on
the whole Lie superalgebra, with each chiral charge sector homogeneous of
weights `a` and `b`, and all three output sectors nonzero. The socket's
same-left and same-right placements require

\[
2a=2,\qquad 2b=-2.
\]

Hence `a = 1`, `b = -1`, and the mixed bracket has weight `a+b = 0`, not
`-1`. The socket contains no odd weights, so this is not an inconsistency
of its definition. It obstructs the stronger claim that these particular
three placements extend to a homogeneous additive grading.

The `FiveGrading` decomposition is an actual direct decomposition, so
nonzero elements cannot be reassigned to overlapping weights. See its
`decomposition` and `decomposition_symm_apply` fields, lines 60–73 of the
first source.

## 4. One-pair surjectivity is stronger than generation

The field `mixed_translation_surjective`, lines 261–268, demands one pair
`Q, Qbar` for every translation. A proof that mixed brackets **span** the
translation module does not discharge it.

For the standard single-channel chiral outer product

\[
P_{\alpha\dot\beta}=u_\alpha v_{\dot\beta},
\qquad u,v\in\mathbb C^2,
\]

the determinant is zero. It cannot represent the Pauli time matrix
`I₂`, whose determinant is one. With an adjoint partner `v = conjugate u`,
the image is restricted further to future null rank-one Hermitian
matrices. Extra independent channels can change this rank bound, but
their concrete carrier and surjectivity proof must be supplied.

The actual finite real chiral owner reflects this limitation:
[`RealChiralDiracSolderingBridge.lean`](../lean/InfoGeometry/Canonical/RealChiralDiracSolderingBridge.lean),
lines 397–424 and 507–524, constructs nilpotent off-diagonal charges and
proves that the upper block of their mixed anticommutator is a real
Pauli translation with **zero Minkowski norm and zero determinant**.
It also proves that the sum of two such future-null vectors is causal.
That theorem does not prove single-pair surjectivity onto all translations.

## 5. Minimal honest implementation contract

Keep the existing interface unchanged. A claimed concrete instance with
nontrivial translation and topological sectors must provide:

- Actual charge submodules and a derived bilinear readout, with an explicit
  equality to the represented anticommutator if operator closure is claimed.
- Nonzero elements of `gNegOne`, `gPosTwo`, and `gNegTwo`; using bottom
  submodules would make the requested surjectivity statements vacuous.
- The three exact inclusions and **single-pair** surjectivity proofs on the
  stated carriers, with the rank obstruction resolved by actual construction.
- A separate account of integer weights versus super-parity. For a Lie
  superalgebra claim, also construct the even action and prove its Jacobi
  compatibility; those are not fields of this socket.

Ordinary same-chirality-zero supertranslations supply useful nonzero mixed
closure but cannot meet a request for nonzero `gPosTwo` and `gNegTwo`.
The native null-translation witness remains useful at its exact proved
scope. No additional abstract socket instance was constructed in this audit.

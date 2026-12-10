# Certified noncommutative automorphy: theorem contract

## Provenance and intent

The unmodified intake is [source.txt](source.txt), supplied as
`Pasted text(20261210-074912).txt` on 2026-12-10. The implementation base is
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. Its pinned compiler is Lean 4.34.1
and its Mathlib revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`.
The intake's reference to a 4.36.0 ecosystem does not change those pins.

The intent is to construct the algebraic transformation law underlying
operator-valued automorphy, and to identify the precise assumptions separating
it from analytic modular forms. No physical interpretation is a theorem target.

## Owner search and reuse

The bounded search covered tracked `lean/InfoGeometry` and `src` owner names,
related definitions, theorem bodies, imports, and representative consumers.
No live declaration database is assumed or cited as current evidence.

| Existing owner | Actual result and role |
| --- | --- |
| `OperatorAlgebra/OperatorMobiusAction.lean` | `operatorMobiusAction` is native `Matrix.mulVec` on `Fin 2 → A`; `operatorMobiusAction_mul` proves homogeneous composition. The new affine chart uses that same native matrix-vector operation and coefficient order. |
| `Algebraic/MatrixAutomorphyFactor.lean` | The existing group-action cocycle interface. Its law is a structure field; this task must derive that law for denominators before constructing the interface. |
| `Algebraic/CartanCocycle.lean` | Existing character/representation readout and stabilizer homomorphism. The unused geometric and proof-tool imports are removed without altering existing declarations. |
| `OperatorAlgebra/OperatorQuasideterminant.lean` | `quasiInv_two_sided` proves the ordered block inverse from explicit two-sided inverse equations. The inverse calculation is already owned and is not duplicated. |
| `Algebra/BlockSchurFactorization.lean` | Ordered rectangular Schur factorization; determinant specialization assumes a commutative coefficient ring. |
| `Canonical/FiniteHeisenbergGroup.lean` | Genuine finite group and explicit central commutator; no analytic Fourier expansion. |
| `Canonical/AlbertCayleyDickson.lean` | Associative operator-Zorn nilradicals and their two-step multiplication. |
| `Canonical/LocalZornProjectiveAction.lean` | A fixed associative Zorn slice, with an explicit boundary against a full nonassociative Möbius action. |
| `Exceptional/AlbertAlgebraSplitJordan.lean` | Split Albert carrier, cubic norm, quadratic adjoint, and adjoint identity; no Euclidean positive cone is inferred. |

The existing row Riccati chart uses `X⁻¹Y`; this task uses the distinct column
chart `(az+b)(cz+d)⁻¹` and never exchanges those conventions.

## Exact targets

The base carrier is an associative, possibly noncommutative semiring `A` for
the chart and an associative ring for subtraction/defect identities. Matrices
are native `Matrix (Fin 2) (Fin 2) A`. Inverses are native units `Aˣ` with a
proof that the unit's value equals the denominator. No total inverse is
postulated for arbitrary elements and no commutativity is assumed.

Write `N(g,z)=g₀₀z+g₀₁`, `J(g,z)=g₁₀z+g₁₁`, and
`F(g,z,u)=N(g,z)u⁻¹`. Given `↑u=J(h,z)`, prove:

1. `F(h,z,u) J(h,z) = N(h,z)`.
2. `Matrix.mulVec h ![z,1] = (fun i => ![F(h,z,u),1] i * ↑u)`.
3. `N(gh,z)=N(g,F(h,z,u)) ↑u` and
   `J(gh,z)=J(g,F(h,z,u)) ↑u`.
4. A second certified denominator `v` yields the composite certificate `v*u`
   and `F(gh,z,v*u)=F(g,F(h,z,u),v)`.
5. A group representation by invertible matrices, certified denominators on
   a specified subset, and a separate proof of preservation construct a
   native `MulAction` and the existing `MatrixAutomorphyFactor`. Action and
   cocycle laws are conclusions, not supplied fields.
6. Twisted pullback through a group-valued representation satisfies the right
   slash-action composition law. Scalar characters remain valid readouts.
7. `(uv)^2-u^2v^2 = u(vu-uv)v`; for group elements squaring respects that
   product exactly when they commute. An explicit pair of invertible integral
   matrices witnesses failure without any scalar replacement.
8. `(x*q)*d=x ↔ x*(1-q*d)=0`. A singular idempotent matrix witnesses failure
   of numerator reconstruction even when it is its own generalized inverse.

The causal dependencies are certificate → reconstruction → ordered numerator
and denominator laws → affine composition → domain action → cocycle → slash
composition. The two obstruction theorems are separate boundary checks, not
analytic extensions.

The constructor has a concrete nonempty consumer: for `G=Aˣ` and the full
domain, `ρ(u)=diag(1,u)` gives `u • z=z*u⁻¹` and `J(u,z)=u`. Thus the
construction supports genuinely noncommuting factor values when `A` is a
noncommutative matrix ring; it is not witnessed only by an empty domain.
In particular, for `A = Matrix (Fin 2) (Fin 2) ℤ` the upper and lower
integral unipotents `U,L` satisfy, at every matrix argument `z`,
`J(UL,z)^2 ≠ J(U,L • z)^2 J(L,z)^2`. This is the conclusion of
`rightScaling_square_cocycle_fails`, with the actual transported argument.

## Claim ledger and limits

| Intake claim | Disposition |
| --- | --- |
| Associative operator fractional transformations have ordered automorphy factors | Exact target with certified denominator and domain hypotheses. |
| Noncommutativity forces vector-valued forms | Corrected: representations and scalar characters both work; naive powers need not. |
| Drazin/MP inverses automatically control cusps or define Siegel Φ | Open analytic bridge. The exact support defect is proved instead. |
| Hermitian matrices over any nonassociative ring are Jordan | Rejected in this generality; a Jordan identity and suitable scalars are required. Octonionic matrix size matters. |
| Split Zorn produces the positive Albert tube domain of E7(-25) | Unestablished and wrong without changing real-form/positivity hypotheses. |
| Split G2/SO(4) is a holomorphic modular domain | Correct boundary: it is not a Hermitian symmetric domain. Quaternionic automorphic forms require additional representation and differential data. |
| A Heisenberg radical automatically supplies a full theta expansion | Unestablished. Distinguish abelianized Fourier coefficients from nonabelian Fourier–Jacobi theory. |
| Every weight-one determinant bundle equals the canonical bundle and has curvature c_P | Rejected as a universal identification; representation, bundle, trace, normalization, and relative cohomology must be constructed. |
| The compression cocycle determines Sugawara c=3k/(k+2) | Open bridge requiring the affine representation, level, invariant form, and normal ordering. |
| A generic modular flow produces modular forms/CM values | Rejected as a general implication; specify an arithmetic quantum statistical system and KMS/GNS hypotheses. |
| Modular transformations act on a fixed noncommutative torus by autoequivalences | Corrected: generally Morita equivalences between different parameters; holomorphic module and connection data are additional. |

Analytic domains, positivity preservation for a named classical or exceptional
group, holomorphy, cusp conditions, arithmetic lattices, Schmid operators,
Fourier expansions, determinant line bundles, WZW representations, and KMS
evaluation are explicit remaining debt. This task does not add structures
whose fields merely assert those missing conclusions.

## Reproducing the focused checks

With the root environment at the pins above, run:

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Algebraic.CartanCocycle \
  InfoGeometry.Algebraic.MatrixAutomorphyFactor \
  InfoGeometry.OperatorAlgebra.OperatorMobiusChart \
  InfoGeometry.OperatorAlgebra.OperatorMobiusAutomorphy \
  InfoGeometry.OperatorAlgebra.OperatorAutomorphyObstructions
```

For the independent declaration audit, generate a Lean consumer with
`tools.quality.reviewed_audit_source.audit_source` on the same five targets.
It rejects missing or empty owners, unsafe or partial declarations, and
axioms other than `propext`, `Classical.choice`, and `Quot.sound`. Run under
the shared lock and reconcile its completion markers with
`parse_audit_output`. The staged and publication gates remain separate.
These checks address the selected modules, not the repository umbrella.

## Literature used to audit the intake

These are mathematical context and boundary references, not Lean proof
certificates. No external theorem is imported as an axiom.

- I. Gelfand, S. Gelfand, V. Retakh, R. Wilson,
  [Quasideterminants](https://arxiv.org/abs/math/0208146): ordered
  noncommutative matrix algebra and invertibility domains.
- A. Zohrabi, P. Zusmanovich,
  [On Hermitian and Skew-Hermitian Matrix Algebras over Octonions](https://web.osu.cz/~Zusmanovich/papers/octonion.pdf),
  §1.5: Hermitian octonionic matrices of size at least four need not be
  Jordan algebras.
- A. Pollack,
  [The Fourier expansion of modular forms on quaternionic exceptional groups](https://mathweb.ucsd.edu/~apollack/FE_MFs_QEGs.pdf),
  introduction and Definition 1.1.1: non-Hermitian quaternionic domains,
  equivariance and the Schmid operator; the main expansion is along the
  abelianization of the Heisenberg radical.
- A. Polishchuk, A. Schwarz,
  [Categories of holomorphic vector bundles on noncommutative two-tori](https://arxiv.org/abs/math/0211262):
  holomorphic module and category data beyond an abstract operator ring.
- A. Connes, M. Marcolli, N. Ramachandran,
  [KMS states and complex multiplication](https://arxiv.org/abs/math/0501424):
  specified arithmetic quantum statistical systems and extremal
  zero-temperature arithmetic evaluations.

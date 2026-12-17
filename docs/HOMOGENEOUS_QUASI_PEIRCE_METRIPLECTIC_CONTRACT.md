> Ported from upstream PR #538. This contract records the PR's original
> reconstruction history and Lean 4.34.1 validation context. The current
> checkout uses Lean 4.36.0; this historical record does not certify the
> current build. The fetched PR source is now available in the local refs.

# Homogeneous quasi-Peirce and Morrison theorem contract

## Provenance and acceptance

This is a fresh derivation of the missing integration from the user's corrected
blueprint and surviving declaration inventories. The original source bytes are
unavailable. The historical commits `085772e431de3714ab17216e9e0048832dea43bb`
and `c7bde45cc7cdf8291b2a560351644a56eec88df6` identify the lost development;
their old acceptance records do not certify these new proof terms.

Reconstruction base: `73513a3e99bd421f234506da4eb17d75121ac39b`. Environment:
Lean `v4.34.1`, mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
Read the accompanying reconstruction report for fresh compiler outcomes, audit
counts, exact commands, source hashes, and the separate root-Lake status.

## Native owners

| File in `lean/InfoGeometry/Algebraic/` | Responsibility |
| --- | --- |
| `HomogeneousQuasiPeirce.lean` | Associative algebra, native submodule and linear operators, additive quartet |
| `HomogeneousQuasiPeirceExamples.lean` | Noncommutative real two-by-two matrix witnesses |
| `DivisionFreeMorrisonMetriplectic.lean` | Real dual-to-vector mobility, positivity, conditional dynamics and calculus |
| `HomogeneousQuasiPeirceMetriplectic.lean` | Import-only entry point |

The Morrison declarations retain the historical public namespace
`InfoGeometry.Algebraic.HomogeneousQuasiPeirceMetriplectic`; their file owner
is `DivisionFreeMorrisonMetriplectic.lean`.

## 1. Polynomial algebra

Assume `[CommRing R] [Ring A] [Algebra R A]` and
`QuasiIdempotent E lam`, meaning exactly `E * E = lam • E`. Define

\[
Q=\lambda1-E,\qquad Z=E+E-\lambda1,\qquad K(X)=ZX.
\]

Distributivity and central scalar multiplication give `EQ=QE=0`,
`Q²=lamQ`, `ZE=EZ=lamE`, and `ZQ=QZ=-lamQ`. Writing `Z=E-Q` then gives

\[
Z^2=E^2+Q^2=\lambda(E+Q)=\lambda^2 1.
\]

The native linear map `homogeneousOperator` therefore squares to λ² times
the identity on the entire algebra. Its native invariant submodule
`horizon E lam` is the actual anticommuting locus `XZ=-ZX`. Expansion gives

\[
XZ+ZX=2(EX+XE)-2\lambda X.
\]

Neither two nor λ is inverted. The equivalence with
`(2 : R) • (E*X + X*E) = (2*lam) • X` is valid in arbitrary characteristic.
`horizonOperator` restricts the native linear map, and `horizonOperator_sq`
is an equality of linear endomorphisms. At λ=1 it is involutive; at λ=0 it
is square-zero.

All three expressions in the corrected main identity expand to the same term:

\[
Z[E,S]=[E,[E,S]]=ESQ+QSE
=\lambda(ES+SE)-2ESE.
\]

`homogeneous_three_way_law` records both equalities. There is no extra
factor of two multiplying the corner sum. Same-corner products vanish, and
the two corner images lie in the horizon with K-eigenvalue relations λ and
-λ. These statements do not assume that the images remain complementary
at the exceptional parameter.

## 2. Additive quartet

For arbitrary `φ : A →+ M`, `[AddCommGroup M]`, the four forms are native
curried additive homomorphisms:

\[
G(X,Y)=\varphi(XY+YX),\quad
\Omega(X,Y)=\varphi(Z(XY-YX)),
\]
\[
\widetilde G(X,Y)=\varphi(Z(XY+YX)),\quad
V(X,Y)=\varphi(XY-YX).
\]

No cyclicity, normalization, positivity, star operation, or R-linearity of φ
is implicit. Associativity and the stated anticommutation hypotheses give
the two Jordan–Lie swaps:

\[
\{ZX,Y\}=Z[X,Y]=-\{X,ZY\},\qquad
[ZX,Y]=Z\{X,Y\}=-[X,ZY].
\]

G and the twisted G are symmetric; Ω and V are alternating and skew. Both
symmetric forms satisfy infinitesimal skew compatibility. On the homogeneous
horizon the exact fundamental-form equations are

\[
G(KX,Y)=\Omega(X,Y),\qquad
\widetilde G(KX,Y)=\varphi(\lambda^2[X,Y]).
\]

The second specializes to V at λ=1. Arbitrary R-scalars stay inside a merely
additive readout. Double-K anti-invariance has the same homogeneous factor;
its ordinary anti-invariance specialization uses λ=1. Zero same-corner
products prove isotropy of all four forms on each corner image.

Under the additional actual cyclicity hypothesis
`∀ X Y, φ (X*Y) = φ (Y*X)`, the commutator readout vanishes. The weighted
reverse product is the negative forward product on the horizon, so the
twisted Jordan readout vanishes too. The even readouts equal two copies of
the older ordered readouts, expressed using addition. This doubling is
distinct from the corrected corner identity.

The zero readout is allowed. No nondegeneracy, maximal isotropy, symplectic
structure, or para-Kähler manifold is inferred from these additive identities.

## 3. Matrix witnesses and failure boundaries

For `P=diag(1,0)`, `X=[[0,a],[b,0]]`, `Y=[[0,c],[d,0]]`, and
`φ([[u,*],[*,v]])=p*u+q*v`, the exact formulas are

\[
G=(p+q)(ad+bc),\quad \Omega=(p+q)(ad-bc),
\]
\[
\widetilde G=(p-q)(ad+bc),\quad V=(p-q)(ad-bc).
\]

The file includes noncommuting matrices and noncyclicity for p≠q. No density
normalization or positivity of p,q is required.

The polynomial family `Elam=[[lam,1],[0,0]]` satisfies `Elam²=lamElam`, and its
zero member is the nonzero nilpotent E=e₁₂. For `D=diag(1,-1)`, D lies in
the horizon, `KD=-2E≠0`, and `K²=0`, including for the restricted operator.
Every sandwich ESE lies in the horizon, but D does not belong to their image.
The upper-entry functional gives V(D,E)=2 while the unscaled second
fundamental-form expression is zero, proving that the homogeneous factor
cannot be omitted.

For `Hop=[[0,1],[1,0]]` and `W=P`, the population readout of the proposed Lax
energy rate is p-q. Thus an arbitrary non-tracial functional used as a Lax
energy does not receive a conservation theorem from the quartet identities.

## 4. Division-free real mobility

Let V be a real module, `V* = Module.Dual ℝ V`, and `G : V* →ₗ[ℝ] V`.
The native form `G.dualMap` is `B(ξ,η)=ξ(Gη)`. The actual linear map is

\[
M_h\xi=h(Gh)G\xi-h(G\xi)Gh.
\]

The definition uses scalar multiplication and native `smulRight` without
normalization. Algebra alone gives `M_h h=0` and `h(M_h ξ)=0`. Symmetry of
B gives symmetry of the corrected pairing and the Gram determinant identity

\[
\xi(M_h\xi)=B(h,h)B(\xi,\xi)-B(h,\xi)^2.
\]

Native `LinearMap.BilinForm.apply_sq_le_of_symm` proves nonnegativity from
`G.dualMap.IsPosSemidef`. If `B(h,h)=0`, the same inequality forces every
`B(h,ξ)=0`; hence the whole corrected map vanishes. The definition and
the boundary conclusion require no division by the energy pairing.

For `v=reversible+M_h s`, the exact balances are

\[
h(v)=h(reversible),\qquad
s(v)=s(reversible)+B(h,h)B(s,s)-B(h,s)^2.
\]

The First Law explicitly assumes `h reversible=0`. The Second Law assumes
positive semidefinite mobility and `0≤s reversible`. For `reversible=J h`,
skewness of J supplies the energy condition; the separate Casimir condition
`J s=0` supplies zero reversible entropy rate. No Jacobi identity is proved.
Adding `γ • W` adds the sources `γ*h W` and `γ*s W`; the radial Second Law
retains the combined source hypothesis.

Native Fréchet chain-rule adapters turn these rates into derivatives along
a supplied differentiable curve in a normed real space. They do not prove
ODE existence or global conservation from local derivative data. The real
plane witness uses energy `fst`, entropy `snd`, corrected direction `(0,1)`,
zero energy rate, and entropy rate one.

## 5. Relation to the existing code and acceptance scope

The existing `OperatorAlgebra.NontracialMorrisonGNSDecomposition` owns a
complex-linear symmetric/skew polarization of ordered commutator products;
it does not supply the homogeneous real mobility construction. Existing
`OperatorAlgebra.PeirceTangentTrace` owns cyclic tangent cancellation under
the first-order idempotent equation. These owners retain their own scopes.
The new arbitrary additive quartet and all-λ identities have direct narrow
Mathlib imports and do not duplicate either interpretation as an assumption.

`OperatorAlgebra.ZornPeirceAssociativeEnvelope` explicitly uses the associative
endomorphism ring `EndCZ` and its CAR generators. That is an appropriate
specialization of the present associative-ring statements. Raw nonassociative
Zorn multiplication does not satisfy `[Ring A]`.

The audit enumerates all declarations by module ownership, including private
and generated declarations. It rejects unsafe/partial definitions, local
axioms, and any transitive axiom outside `propext`, `Classical.choice`, and
`Quot.sound`. Compiler success, source scans, semantic review, and historical
evidence are recorded separately. All compiler/cache operations use the
maintained shared FIFO lock; pins remain unchanged.

Global period, degree, Hopf-bundle, WZW, nondegeneracy, and analytical existence
need their own constructions and hypotheses and are outside this contract.

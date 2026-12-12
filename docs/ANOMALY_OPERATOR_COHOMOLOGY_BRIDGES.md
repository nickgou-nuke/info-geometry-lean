# Operator, index, and cohomology bridges

This change formalizes the algebraic content of the anomaly-bridge proposal
received on 2026-12-04. It preserves the different meanings of operator
defect, integer index, and cohomology class. The finite dependency diagram is
checked independently of those mathematical constructions.

> Reconciliation note: this document records the source-level owner contracts from upstream PR #500. The corresponding newly integrated Lean owners are awaiting the repository’s locked build checks in this checkout; treat theorem promotion as pending until those checks complete.

## The actual operators and maps

| Owner | Carrier and construction | Main contract |
| --- | --- | --- |
| `Algebra/FiniteRankTrace` | A vector space over a field; finite-rank endomorphisms are the image of the native tensor-to-Hom map | Tensor contraction defines a trace on actual finite-rank operators, cyclic with an arbitrary ambient factor |
| `Canonical/ProjectorCompressionCurvature` | An associative ring and an idempotent | Compression curvature equals the double projector commutator and satisfies the operator Bianchi identity |
| `Canonical/ProjectorFiniteRankCocycle` | An actual Lie representation with finite-rank crossing commutators | Taking the constructed trace gives the existing `VirasoroProject.LieTwoCocycle` type |
| `Canonical/FinitePolarizationExactness` | A finite-rank idempotent on an arbitrary ambient vector space | The cocycle is the coboundary of the computed one-cochain; finite image is sufficient, without a converse |
| `OperatorAlgebra/WittHalfDensitySea` | `ℤ →₀ ℚ`, the algebraic half-density representation | Actual finite-column operators and a finite crossing sum produce the positive Virasoro cubic coefficient |
| `Canonical/WittFiniteRankCocycleBridge` | That representation and that finite-rank trace | The universal compression cocycle equals the existing Virasoro cocycle and has nonzero cohomology class |
| `Canonical/CertifiedObliqueAnomalyBridge` | `EuclideanSpace ℝ (Fin 2)` | One certified operator produces both nonzero Drazin–Moore–Penrose anomalies and a nonzero dilation gap |
| `Canonical/DrazinGeneralizedKernelIndex` | Real endomorphisms with finite chiral generalized-kernel sectors | A computed integer index, independence of Drazin index bound, its finite-rank trace formula, and the index-one Dirac comparison |
| `Canonical/EndpointAssociatorObstruction` | Actual elements of an associative group | An exact global factor set has trivial associator and cannot realize the explicit nonzero cubic phase |
| `Order/AnomalyBridgeDependencyPoset` | A native finite bounded partial order | Exact covers and reachability, width, non-lattice and non-graded properties, and nine paths giving a subdivision certificate |

Paths in the table are relative to `lean/InfoGeometry`.

## Compression and the correct sign

For `compress P X = P * X * P`, the standard commutator convention gives

\[
K_P(X,Y)=[PXP,PYP]-P[X,Y]P
 =P[[P,X],[P,Y]]P
 =PY(1-P)XP-PX(1-P)YP.
\]

The positive double-commutator formula in the proposal is correct. Its
displayed expansion with the two crossing terms in the opposite order is
not. The new owner reuses the established
`PeirceCompressionCurvature` identities and exposes the Bianchi identity.
The `2 × 2` witness `P = E₀₀`, `X = E₀₁`, `Y = E₁₀` has curvature `-E₀₀`.

If every `[P,ρ(X)]` has finite rank, so does every `K_P(X,Y)`. The finite-rank
trace annihilates each commutator on the right of Bianchi, giving the scalar
cocycle identity. Neither a trace law nor the desired cocycle equation is a
field supplied by a caller.

Native `LinearMap.trace` on an infinite-dimensional ambient space is not the
finite-rank-operator trace used here. `FiniteRankTrace` constructs that trace
through the injective map `V* ⊗ V → End(V)`, proves equivalence with native
finite-dimensional range, and compares with native ambient trace only when
the ambient space is finite-dimensional.

## The explicit Witt sea

The representation and cutoff are

\[
\rho(L_m)e_k=\left(k-\frac{m+1}{2}\right)e_{k-m},
\qquad Pe_k=\mathbf1_{k>0}e_k.
\]

They obey the existing owner's convention `[L_m,L_n]=(m-n)L_{m+n}`.
Finite-column expansions prove restrictedness for every Witt element, not
only for individual modes. The operator curvature, its finite trace, and the
sum of squares are calculated before identifying the existing cocycle:

\[
\gamma_P(L_m,L_n)=\delta_{m+n,0}\frac{m^3-m}{12}.
\]

For positive `m`, it is `γ_P`, rather than `-γ_P`, that equals the crossing
sum of squares. Crossing rank is at most `|m|`; it need not equal `|m|`.
At `m = 1`, the possible crossing coefficient vanishes and the commutator
is zero. Nontrivial cohomology is obtained from the proved identification
with the existing nonzero Virasoro class, not from divergence of a proposed
primitive.

For finite-rank `P`, the primitive is the actual one-cochain
`β(X) = -tr_fin(P * ρ(X))`, and `γ_P = β.bdry` in the owner's positive
boundary convention. Finite-dimensional image has no necessity converse:
identity polarization on `ℕ →₀ ℚ` has infinite-dimensional image and zero
compression cocycle for every representation.

## One certified operator and the computed index

The existing matrix witness

\[
A=\begin{pmatrix}1&1\\0&0\end{pmatrix},\qquad
A^D=A,\qquad A^+=\begin{pmatrix}1/2&0\\1/2&0\end{pmatrix}
\]

is transported faithfully to continuous linear endomorphisms of the real
Euclidean plane, including multiplication and adjoints. It instantiates the
actual `CertifiedInverseKernel`. Its right anomaly is `-E₀₁`, its left
anomaly is `[[1/2,1/2],[-1/2,-1/2]]`, and both are nonzero.

The generalized kernel of a Drazin inverse is the **range** of `1 - A*D`.
The chiral index counts its intersections with the positive and negative
grading ranges. Finite-dimensional counted sectors are required, so infinite
dimension cannot silently turn `finrank` into a zero count.

The formula `tr_fin(Γ(1-AD)) = index` holds for arbitrary ambient dimension,
with finite chiral sectors, `Γ² = 1`, and preservation of the complementary
projector. Finite-dimensionality of the generalized kernel supplies the
finite-sector condition. The proof constructs both actual chiral range
projections, proves their finite rank, and computes their tensor traces from
bases of their images. In finite ambient dimension this also gives the native
`LinearMap.trace` formula. Both commuting and anticommuting relations between
`Γ` and `A` supply the required preservation. The existing `Fin 32` Drazin
readout receives a constructor whose index field is computed from these sectors.

The comparison with the existing Dirac Fredholm index uses exponent one,
where the generalized kernels are the ordinary kernels. A general exponent
would require an additional kernel-stabilization theorem. No determinant is
identified with this additive integer index.

## Endpoint and descent boundary

For actual group elements `U(g)`, put
`Ω(g,h) = U(g)U(h)U(gh)⁻¹`. Then

\[
\operatorname{Ad}_{U(a)}\Omega(b,c)\,
\Omega(a,bc)\,\Omega(ab,c)^{-1}\,\Omega(a,b)^{-1}=1.
\]

Thus these data cannot realize the nonzero cubic `Z₂` phase. The new owner
proves this obstruction for the explicit expression
`ZMod.toAddCircle (a * b * c)`. This group-level obstruction needs no
cohomology assumptions. The separate `WittenBoundaryExtension16` owner
contains the nonzero `H³` class and its `Z₄` pullback trivialization.

A spatially localized endpoint construction needs additional localization
or outer-action data and proofs of centrality, normalization, and the
cocycle identity. An arbitrary nonassociative Zorn multiplication does not
provide those constructions by itself.

The proposal also does not specify the differential graded algebra,
connection, curvature, or invariant polynomial needed for Stora–Zumino
descent. This change does not replace the existing Green–Schwarz interface
with a structure that merely assumes the desired descent equations. A
concrete descent construction and its boundary integration remain open.

## The finite diagram

The twelve labels have exactly nineteen covers, with seventeen unit-height
edges and two height jumps. The displayed height is strictly monotone but
is not a cover rank. The order has width four and a unique four-element
antichain; it is not a lattice. The native graph owner constructs nine
paths with distinct branch vertices and disjoint interiors, giving the
explicit data of a `K₃,₃` subdivision. It does not claim a native planarity
theorem in the absence of the corresponding embedding/minor API.

These finite combinatorial theorems do not prove the operator or cohomology
claims attached to the labels. The substantive bridges are the actual maps
and identities in the separate owners above.

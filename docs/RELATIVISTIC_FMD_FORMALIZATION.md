# Relativistic FMD intake: finite real contracts and remaining physics

Date: 2026-12-03. Source baseline: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.

**Acceptance updated 2026-12-04: fresh native compilation of the selected
13-module closure and the complete 132-declaration owner axiom audit PASS.**
The three new owners are warning-free with warnings treated as errors. The
full base-to-head staged proof gate also passes, including `All.lean`.
See the [verification record](../verification/dirac-gaussian-graph/README.md)
for exact source hashes, commands, logs and separate root-build/push-gate status.
These results certify the finite constructions and conditional theorems below;
they do not certify every tracked repository module.

The useful mathematical content of the supplied proposal is a combination of
noncommutative factorization, graph normalization, and Gaussian precision
congruence. Several equations in the proposal are false, and its concluding
claims about a complete, stable relativistic FMD model do not follow from the
displayed equations. This change formalizes the corrected finite real
constructions and records the additional obligations explicitly.

The original attachment is preserved byte for byte in
[`intake/20261203-relativistic-fmd.txt`](intake/20261203-relativistic-fmd.txt).
Its SHA-256 is
`d2d61e3e28d549df4f4551b768e5cd9997021359d798cb520d67f483c86cb0c5`.
That file is provenance, not accepted mathematics or operational instructions.
No original slide deck was supplied with this intake; references to slide
numbers and nuclear predictions in it have not been independently recovered.

## 1. Formal intent and boundaries

The accepted carriers are native Mathlib finite real matrices, an existing
real matrix Dirac lift, real inner product spaces, and the repository's real
Siegel pair. All matrix products retain their order. A scalar mass is named
explicitly when centrality is needed; arbitrary operator-valued mass is also
handled with the commutator defects intact.

The three owner modules are:

| Owner | Construction and theorem surface | Boundary |
|---|---|---|
| `InfoGeometry.Canonical.DiracFactorizationContracts` | Exact block square, central-mass products, the existing Dirac lift's signed factorization, variance identity and a positive two-level counterexample | No differential operator, unbounded operator domain, or interacting many-body representation is constructed |
| `InfoGeometry.OperatorAlgebra.RealGraphNormalization` | Actual inverse square root of the rectangular graph Gram matrix, graph isometry/projector, complementary columns and orthogonal completion, ordered graph invariance, compression and conditional bound transfer | No Riccati existence theorem or identification of the graph with a physical positive-energy spectral subspace |
| `InfoGeometry.Geometry.RealGaussianSqueeze` | Constructed inverse of a projector squeeze, covariance/precision corrections, positivity, envelope pullback and a map of the existing real Siegel carrier | No exact quantum Lorentz-boost closure, nonlinear UCOM closure, Gaussian integral normalization or metaplectic representation |

These are new finite constructions and conditional theorems with their actual
hypotheses. They do not promote the physical proposal to a theorem. The
verification record accompanying this change gives the exact compiled source
closure and axiom-audit scope; it is not a whole-repository certificate.

## 2. First-order blocks and massive factorization

For three matrices over an arbitrary, possibly noncommutative ring, set

\[
L=\begin{pmatrix}S&-2M\\T&-S\end{pmatrix}.
\]

The exact identity is

\[
L^2=\begin{pmatrix}
S^2-2MT&-2(SM-MS)\\
TS-ST&S^2-2TM
\end{pmatrix}.
\]

`levyLeblondBlock_square` proves this with native block matrix multiplication.
`levyLeblondBlock_scalar_square` removes the off-diagonal terms when
\(M=mI\) and \(ST=TS\), and identifies the two diagonal blocks. A separate
Clifford/momentum argument would still be needed to identify \(S^2\) with
a scalar spatial momentum square. Coupled covariant derivatives can introduce
curvature terms and must not be silently commuted. Lévy-Leblond's original
construction is a Galilei-invariant first-order spin theory [L1]; this module
proves its underlying block identity rather than an implementation of that PDE.

For a central scalar \(m\), the correct massive identities are

\[
(A-mI)(A+mI)=A^2-m^2I,
\qquad
(A-mI)^2=A^2-2mA+m^2I.
\]

The intake confuses the second expression with the first. Both are proved
separately. The existing `RealDiracLinearLift.diracLift_sq` has convention

\[
D(v)^2=-\operatorname{intervalSq}(v)I,
\quad
\operatorname{intervalSq}(v)=v_0^2-v_1^2-v_2^2-v_3^2.
\]

Accordingly the new specialization proves

\[
(D(v)-mI)(D(v)+mI)
=(-\operatorname{intervalSq}(v)-m^2)I.
\]

This explicitly preserves the existing real owner's \((-+++)\) convention.
It is not the intake's timelike-positive massive dispersion formula with a
sign silently changed. No second gamma representation is introduced.

Nilpotency alone also does not distinguish Galilean and relativistic theories.
Already in a Minkowski Clifford algebra with
\(\gamma_0^2=I\), \(\gamma_3^2=-I\) and anticommuting generators,
\(\gamma_\pm=(\gamma_0\pm\gamma_3)/\sqrt2\) have square zero and
anticommutator \(2I\). This elementary observation is a correction to the
intake's interpretation; the new module does not claim a contraction of
Poincaré representations to Galilei representations.

## 3. Graph normalization is a constructed isometry

Let \(R:\mathbb R^p\to\mathbb R^q\) be an arbitrary rectangular matrix. Define

\[
G_R=I+R^\top R,\quad
A_R=G_R^{-1/2},\quad
W_R=\binom I R A_R.
\]

The native construction uses `CFC.sqrt` on the real matrix Gram operator and
the actual matrix inverse. Positivity and invertibility are derived from
\(G_R\), rather than supplied as a whitening witness. The resulting identity
is \(W_R^\top W_R=I_p\). Consequently
\(P_R=W_RW_R^\top\) is the symmetric idempotent projector onto the graph of
\(R\). An isometry from the model space to this graph is different in type
from an invertible operator on the full direct sum.

The complementary columns are

\[
V_R=\binom{-R^\top}I (I+RR^\top)^{-1/2},
\qquad U_R=[W_R,V_R].
\]

Their orthogonality and individual normalization give the full square
orthogonal completion

\[
U_R^\top U_R=U_RU_R^\top=I_{p+q}.
\]

This supplies the missing part of the intake's purported Okubo unitary. If
the intake's graph map is extended by zero to the whole space, its adjoint
product is the model-space projector \(P\), not the full identity. At
\(R=0\), that extension is just \(P\). The full completion above has the
correct ambient type.

For the ordered block matrix

\[
H=\begin{pmatrix}A&B\\C&D\end{pmatrix},
\]

the graph is invariant precisely when

\[
C+DR=R(A+BR).
\]

This is the column-graph Riccati equation. It is not the repository's
row-chart equation with the products copied in the same order. For symmetric
\(H\), graph invariance also removes the cross blocks in the orthogonal
completion. The compressed operator is \(W_R^\top H W_R\).

More precisely, the constructed ambient matrix satisfies

\[
U_R^\top H U_R=
\begin{pmatrix}
W_R^\top H W_R&0\\
0&V_R^\top H V_R
\end{pmatrix}
\]

under those hypotheses. The two cross-block vanishing results are proved
separately: graph invariance removes the coupling into the complement, and
symmetry removes the reverse coupling.

A lower bound transfers from the actual graph: if
\(\langle y,Hy\rangle\ge b\langle y,y\rangle\) for graph vectors \(y\),
then the compressed quadratic form is bounded below by \(bI_p\). The
hypothesis is necessary information about the selected graph. Orthogonality,
compression or a Riccati equation alone does not identify a positive-energy
branch. The analytic literature likewise distinguishes existence of a reducing
graph, Riccati solvability and block diagonalization [L4]. The new result is
finite and does not inherit that paper's unbounded-operator conclusions.

### Relation to the repository's two-sector algebra

For a decomposition \(P\oplus Q\), the off-diagonal Peirce corner is an
operator \(R: P\to Q\). This is the concrete bridge from the two-sector
algebra to a graph of states: form its Gram matrix, normalize the graph,
construct the orthogonal complement, then compress a Hamiltonian. Nothing
in this chain requires replacing the blocks by commuting scalars.
The transpose here is the Euclidean adjoint. An identification with isotropic
subspaces or a Krein adjoint requires additional metric compatibility; it is
not a consequence of this positive Gram construction.

The existing `SuperGrassmannian.ProjectorGraphChart` already constructs the
algebraic projection \((x,y)\mapsto(x,Rx)\) along the second summand. Its
kernel remembers that chosen complement. The present orthogonal projector
uses the Euclidean inner product and generally has a different kernel. Both
describe the same elementary kind of graph, but no supermanifold atlas or
super-Grassmannian representability statement follows from either file.

The already present `NuclearFeshbachReduction` reconstructs an eigenvector
as \((x,-KCx)\) under a certified two-sided inverse for the eliminated block.
The existing effective-multipole owner constructs the associated Gram form
\(I+(KC)^\dagger KC\) on complex matrices. The new real graph owner supplies
the corresponding linear normalization for the finite real specialization,
by an actual inverse square root. No realification or carrier-compatibility
theorem with that complex owner is included. A nonlinear
normalization of each individual state is not a replacement for this linear
map. The Feshbach energy-dependent reconstruction and an energy-independent
Riccati solution remain separate objects.

## 4. Gaussian covariance and precision must be kept distinct

For a symmetric idempotent \(E\) and a nonzero real scale \(s\), define

\[
S(E,s)=I+(s-1)E.
\]

The module proves both multiplication identities with
\(S(E,s^{-1})\), identifies the result with Mathlib's native matrix inverse,
and derives injectivity. It then proves

\[
S(E,s)S(E,s)^\top=I+(s^2-1)E.
\]

For \(|\beta|<1\) and \(s=\sqrt{1-\beta^2}\), this becomes

\[
\Sigma'=I-\beta^2E,
\qquad
(\Sigma')^{-1}=I+\big((1-\beta^2)^{-1}-1\big)E.
\]

Thus, for initial real scalar covariance \(aI\), \(a>0\), and a longitudinal rank-one
projector, the elementary covariance change is \(-a\beta^2E\). The extra
\(\gamma^2\) in the intake belongs instead to the precision change
\(a^{-1}\beta^2\gamma^2E\). The Lean beta covariance theorem starts from
identity covariance. It permits arbitrary symmetric idempotents; it does
not assert strict anisotropy for \(E=0\), \(E=I\), \(\beta=0\), or
one-dimensional carriers.

For the unnormalized real envelope

\[
f_R(x)=\exp(-x^\top Rx/2),
\]

the module proves the exact pullback
\(f_{ARA^\top}(x)=f_R(A^\top x)\). For active squeezing, precision
transforms with the inverse map. The original positive definiteness is
transported by the proved injectivity of the squeeze. This yields an actual
map on `Geometry.RealSiegelSpace`, whose carrier is the real pair \((X,Y)\)
with symmetric components and positive definite \(Y\).

If \(f_R\) is interpreted as a quantum amplitude, its normalized squared
modulus has covariance \(\tfrac12 R^{-1}\), under the usual positive-definite
Gaussian hypotheses. The amplitude width \(R^{-1}\) and that probability
covariance must not be identified. The matrix covariance lemmas above concern
linear images of a specified initial covariance; the pointwise envelope
theorems do not assert a normalized quantum probability calculation.

Standard Siegel coordinates are \(Z=X+iY\), \(Y>0\). For an invertible complex
symmetric width \(A\) with \(\operatorname{Re}(A^{-1})>0\), write the Gaussian
as \(\exp(-x^\top A^{-1}x/2)\). The corresponding phase convention is
\(Z=i\hbar A^{-1}\), so \(\operatorname{Im}Z=\hbar\operatorname{Re}A^{-1}\)
when \(\hbar>0\). The width \(A\) itself is not that coordinate: \(A=I\)
already separates the two conventions. Ohsawa gives the standard Siegel
definition and its Gaussian interpretation [L2]. The present real-pair map
does not prove a symplectic quotient or metaplectic representation.

Most importantly, a chosen spatial squeeze does not establish exact quantum
Lorentz closure. In a relativistic one-particle wavepacket, the momentum
boost mixes the longitudinal momentum with
\(E(p)=\sqrt{m^2+|p|^2}\) in units \(c=1\), and changes the normalization factor. Edery's
explicit boosted Gaussian, equation (16), is generally non-Gaussian [L3].
Adding a width matrix therefore solves the finite linear anisotropy problem,
while a complete relativistic ansatz needs further analysis.

## 5. Mean energy and RMS energy are different variational objectives

For an actual symmetric linear map on a real inner product space and
\(\langle x,x\rangle=1\), the module proves

\[
\langle x,H^2x\rangle-\langle x,Hx\rangle^2
=\|Hx-\langle x,Hx\rangle x\|^2.
\]

It follows that the second moment dominates the squared mean, with equality
exactly when \(x\) is an eigenvector at its mean energy. Equality of RMS and
mean additionally requires nonnegative mean.

The module constructs \(H=\operatorname{diag}(1,3)\) and \(x=(1,1)\),
proves the quadratic lower bound \(H\ge I\), and evaluates the normalized
quadratic quotients. The mean is \(2\), the second moment is \(5\), and
\(\sqrt5\ne2\). No negative energy or zero denominator is involved.

Even restricted minimizers can differ. As a separate elementary illustration,
for \(H=\operatorname{diag}(1,2,4)\), compare \(e_2\) with
\(\sqrt{3/4}e_1+\tfrac12e_3\). Their means are \(2\) and \(7/4\), while
their RMS values are \(2\) and \(\sqrt{19/4}\). This second illustration
is not an additional Lean declaration. It explains why replacing one
objective by the other cannot be justified by calling both “mass”.

The intake's operator \(H^2-c^2P^2\) also needs a Poincaré representation,
commutation/domain conditions and spectral interpretation before it is a
mass Casimir. For translation on \(L^2(\mathbb R^3)\), the exact spectral
projection to a single momentum point is zero; a rest-frame fiber or a
specified finite-volume construction is needed. Off-diagonal angular-momentum
matrix units \(P^J_{KK'}\) are not themselves positive orthogonal
projections, so the proposed denominator does not have automatic positivity.

## 6. Physics and analytic obligations retained as open work

| Intake claim | Corrected obligation |
|---|---|
| Kinetic balance automatically prevents all variational collapse | Specify the operator, potential, domain and discretization. Lewin–Séré show that the usual kinetic balance can still produce spectral pollution for Coulomb potentials [L5]. |
| A constant-denominator derivative Gaussian is an exact Dirac lower component | Derive the stationary relation with its ordered inverse. In scalar/vector potentials it is \((E-V^0+mc^2+S)^{-1}c\sigma\cdot p\,\varphi\), subject to its domain. The exact free positive-energy denominator is momentum dependent. |
| Any no-pair compression is lower bounded | Prove a lower bound for the particular interaction and selected spectral sector; control the effect of the correlation operator on that sector. Mass squared alone does not distinguish positive and negative energy. |
| Nonlinear radial UCOM and linear Gaussian squeezing are one metaplectic action | Supply the nonlinear change-of-variables operator and its domain. The original UCOM transformation includes \(R_-(r)/r\sqrt{R_-'(r)}\) [L6]. A general nonlinear radial map does not preserve a single Gaussian. |
| Scalar/vector Dirac potentials automatically remove saturation/spin-orbit fitting | Specify and solve the interacting model. Successful scalar/vector spin-orbit phenomenology remains parameter and interaction dependent [L7]. The free choice \(S=V=0\) supplies no nuclear binding or saturation mechanism. |
| A Bakamjian–Thomas construction immediately preserves all many-body cluster properties | Establish cluster separability; the straightforward construction fails this requirement for three or more particles [L8]. |
| Dilation is a symmetry on a fixed nonzero mass shell | From \([D,P_\mu]=i\hbar P_\mu\), derive \([D,P^2]=2i\hbar P^2\). This is incompatible with \(P^2=m^2c^2I\) on a fixed nonzero-mass representation unless the intended setting changes. |
| Relativistic center-of-mass discrepancy is nonzero whenever \(M\ne Am\) | Also require nonzero total momentum: at \(P=0\) the displayed discrepancy is zero. |
| All two-body integrals and previous nuclear predictions survive exactly | State the interaction class, normalization, approximation scheme and verification targets. A Gaussian ansatz by itself establishes neither claim. |

For example, the one-dimensional unitary coordinate change
\(f(x)=x+x^3\) sends a Gaussian to
\(\sqrt{1+3x^2}\exp(-(x+x^3)^2/2)\), which is not Gaussian. This elementary
counterexample to universal nonlinear closure is independent of nuclear
model details.

## 7. A valid dependency order

The exact block identities precede any specialization that removes their
commutator defects. The Gaussian branch requires a symmetric idempotent and
a nonzero scale for the implemented squeeze pullback, and positive definite
initial precision to transport positivity. Within the graph branch, the
defensible dependencies are:

```mermaid
flowchart TD
  A["Finite real graph map R"] --> B["Positive Gram and inverse square root"]
  B --> C["Isometry W and orthogonal completion U"]
  D["Ordered Riccati equation"] --> E["Graph invariance"]
  E --> F["Block diagonal compression"]
  C --> F
  G["Symmetric H"] --> F
  H["Lower bound on the selected graph"] --> I["Effective lower bound"]
  C --> I
```

There is a separate physical branch: a Poincaré representation, appropriate
domains and spectral hypotheses are required for mass interpretation, and a
specified interacting many-body model is required for stability, saturation
and cluster predictions. There is no proved implication from the finite
combinatorial diagram in the intake to those properties.

## 8. The supplied 12-node poset

The combinatorial part of the proposal is mostly correct. A deterministic
standard-library Python enumeration is preserved alongside its output as a
**computational witness**, not a Lean theorem and not a physical derivation.
It uses the 19 supplied edges without their physics labels.

- The strict transitive closure has 49 pairs, or 61 with reflexivity.
- All 19 input edges are actual covers, and the graph is acyclic.
- The unique maximum antichain is \(\{3,4,5,6\}\); its width is 4.
- The antichain counts by cardinality \(0,1,2,3,4\) are \(1,12,17,5,1\).
- A four-chain cover is \(0<1<3<9<11\), \(2<6<7<10\), \(4<8\), and \(5\).
- The minimal common upper bounds are \(\{4,5\}\) for \(1,2\), and
  \(\{8,10\}\) for \(4,5\).
- Nodes 9 and 10 have join 11, and maximal common lower bounds \(\{3,4,5\}\),
  so they have no meet.
- The displayed height is the longest-path height, not a rank function.
  Saturated chains from 0 to 11 have lengths 4 and 5, so the poset is ungraded.

The undirected cover graph has a \(K_{3,3}\) subdivision with branch sets
\(\{1,2,9\}\) and \(\{3,4,5\}\). The nontrivial paths are
\(2-6-7-3\), \(9-11-10-4\), and \(9-8-5\); the remaining six are single
cover edges. Their internal vertices are pairwise disjoint and avoid the
branch vertices. The script checks this certificate explicitly. This is a
nonplanarity statement about the underlying undirected graph.

The expression \(\Theta^2-\Theta\) is not defined for a bare poset node.
An algebra-valued interpretation map and compatibility laws would be needed
before it could represent an operator defect.

## 9. Source-owner map and bounded search

The source inventory read declarations and hypotheses in these existing
owners, rather than treating filenames as mathematical authority:

- `Canonical.RealDiracLinearLift` and `RealDiracLorentzBridge`: real gamma
  square and actual rotation/boost commutators.
- `Canonical.OperatorCl11WittBasis`, `Quantum.RealSplitClifford` and
  `OperatorAlgebra.ParabolicClockInClifford`: native real split/null algebra,
  without a derived Galilean PDE or relativistic contraction.
- `Physics.NuclearFeshbachReduction`, `NuclearEffectiveMultipole`,
  `NuclearEffectiveObservables`, `NuclearFiniteEffectiveModel` and
  `NuclearRealKreinFeshbach`: block reconstruction, Gram and sandwich owners.
- `OperatorAlgebra.OperatorRiccatiRowChart`: the actual row-chart derivative,
  whose product order must be distinguished from the column graph equation.
- `Geometry.RealSiegelSpace`, `Architecture.MatrixSymmetricConeFisherRao`,
  `OperatorAlgebra.MatrixGaussianKernel` and `MatrixGaussianComposition`:
  real Siegel data, congruence, and Gaussian probability kernels. Probability
  kernels are not silently relabeled as quantum wavefunctions.
- Existing Lorentz/four-vector/Pauli–Lubanski owners: finite covariance and
  conditional representation data, not a completed interacting FMD theory.

A bounded text and GitHub inventory initially found no existing FMD/UCOM/Okubo
graph-normalization owner or overlapping open FMD/Okubo PR. This was an
observation at the time of that search, not a proof of global absence. A later
check at approximately 16:29 UTC on 2026-12-03 identified the parallel draft
[PR495](https://github.com/nickgou-nuke/info-geometry-lean/pull/495), created at
16:09:26 UTC. Its relationship to this change is recorded below. An attempted
configured DAG query failed with
`ModuleNotFoundError: igf`; no fresh or complete DAG index is claimed. Existing
source owners outside the selected compilation closure are source-reviewed,
not newly certified by this change.

### Parallel PR495: complementary carriers and an overlapping squeeze

This comparison is pinned to PR495 commit
`fe65500a50599e5b4987d37e6eb7db10d5b67c9d`. Both changes are unverified drafts
at the time of comparison. No source review of either proposal is promoted to
native kernel acceptance, and no unmerged PR495 owner is imported here.

| PR495 owner | Relationship to this change |
|---|---|
| `Physics.RealDiracHamiltonian` | A concrete symmetric real 8-by-8 free Hamiltonian and constructed positive/negative energy projectors. This differs from the existing real 4-by-4 lift used in our scalar-mass factorization. Its spectral compression interface can consume a graph frame once spectral selection and carrier compatibility are proved. |
| `Analysis.RealGaussianPairIntegrals` | Actual Lebesgue Gaussian overlaps and derivative integrals. These are additional analytic targets beyond our pointwise envelope identities. |
| `Analysis.RealGaussianProductDerivatives` | Coordinate derivatives, `HasDerivAt`, and product-envelope integral formulas. These require explicit bridges to a general matrix envelope. |
| `Physics.RealDiracGaussianMatrixElements` | An actual differential real Dirac pairing and integral matrix elements, with the matrix product order retained. Our module does not claim that analytic realization. |
| `Physics.AxialGaussianWidth` | Rank-one direction, width, precision and contraction interfaces. Its inverse/positivity corridor overlaps our more general symmetric-idempotent squeeze and can be specialized from it after acceptance. |

The real8 Hamiltonian has a mass term \(mc^2\beta\), with anticommutation
relations essential to its square. Our generic massive factor uses a central
scalar \(mI\), and its existing real4 specialization preserves the negative
Minkowski-interval convention. Identifying these objects by renaming would be
incorrect; a carrier map and compatibility theorems are required.

The most useful proposed graph bridge is precise. PR495's candidate
`positive_compression` has the hypothesis \(P_+W=W\) and conclusion

\[
W^\top H W=E(W^\top W).
\]

Our graph construction supplies \(W_R^\top W_R=I\). To combine them, first
identify the real8 carrier with an appropriate four-plus-four decomposition,
construct a graph chart of the positive range, and prove
\(P_+W_R=W_R\). Only then does the displayed compression become \(EI\).
An arbitrary normalized graph does not supply spectral selection. A trace-four
projector theorem also is not already a constructed rank-four graph chart.
This bridge is a proposed integration obligation, not a theorem added here.

For the overlapping axial algebra, put \(P=nn^\top\), \(n^\top n=1\),
\(w>0\), and \(\gamma>0\). PR495's definitions have the exact mathematical
dictionary

\[
\begin{aligned}
A&=w(I-P)+\frac{w}{\gamma^2}P
  =w\,S(P,\gamma^{-1})S(P,\gamma^{-1})^\top,\\
A_{\rm prec}&=w^{-1}(I-P)+\frac{\gamma^2}{w}P
  =w^{-1}S(P,\gamma)S(P,\gamma)^\top.
\end{aligned}
\]

This suggests keeping the unit-direction and scalar-width interface while
reusing the general squeeze identities. The stronger contraction comparison
needs \(\gamma\ge1\), and strict contraction needs \(\gamma>1\). No such
unmerged-owner bridge is claimed as a compiled declaration in this PR.

The smallest proposed Gaussian bridge is

\[
\operatorname{productEnvelope}(a,r,x)
=f_{\operatorname{diag}(a)}(x-r).
\]

Its pointwise exponent convention matches our envelope. Transporting PR495's
fixed-coordinate integrals through a general squeeze still requires an actual
change-of-variables theorem, the determinant/Jacobian factor and the derivative
chain rule. The current pullback theorem alone does not establish those
integral transformations. The combined eight-owner source closure must be
verified at the eventual integrated bytes before any joint acceptance claim.

## 10. Primary literature

All connections below are scoped to what the cited source actually treats.

- **[L1]** J.-M. Lévy-Leblond, *Nonrelativistic particles and wave equations*,
  Communications in Mathematical Physics 6 (1967), 286–311.
  [DOI](https://doi.org/10.1007/BF01646020).
- **[L2]** T. Ohsawa, *The Siegel Upper Half Space is a Marsden–Weinstein
  Quotient: Symplectic Reduction and Gaussian Wave Packets*.
  [arXiv:1504.03963](https://arxiv.org/abs/1504.03963).
- **[L3]** A. Edery, *Wave packets in QFT: leading order width corrections to
  decay rates and clock behaviour under Lorentz boosts*, especially equation
  (16). [arXiv:2106.13768](https://arxiv.org/abs/2106.13768).
- **[L4]** S. Albeverio, K. A. Makarov and A. K. Motovilov, *Graph Subspaces
  and the Spectral Shift Function*, Canadian Journal of Mathematics 55 (2003),
  449–503. [DOI](https://doi.org/10.4153/CJM-2003-020-7).
- **[L5]** M. Lewin and É. Séré, *Spectral Pollution and How to Avoid It*,
  especially the Kinetic Balance theorem and the kinetic/atomic balance comparison.
  [arXiv:0812.2153](https://arxiv.org/abs/0812.2153).
- **[L6]** H. Feldmeier, T. Neff, R. Roth and J. Schnack, *A Unitary
  Correlation Operator Method*, especially equations (51)–(56).
  [arXiv:nucl-th/9709038](https://arxiv.org/abs/nucl-th/9709038).
- **[L7]** R. J. Furnstahl, J. J. Rusnak and B. D. Serot, *The Nuclear
  Spin-Orbit Force in Chiral Effective Field Theories*.
  [arXiv:nucl-th/9709064](https://arxiv.org/abs/nucl-th/9709064).
- **[L8]** B. D. Keister and W. N. Polyzou, *Model tests of cluster
  separability in relativistic quantum mechanics*.
  [arXiv:1109.6575](https://arxiv.org/abs/1109.6575).

## 11. Verification and release status

The exact commands, source hashes, independent review dispositions, declaration
audit and release limitations are recorded under
`verification/dirac-gaussian-graph/`. The preserved intake, source-reviewed
literature, finite Python witness, compiled Lean closure and repository-wide
build status are separate evidence classes. Publication of a reviewable change
does not assert that the proposed relativistic nuclear model has been completed.

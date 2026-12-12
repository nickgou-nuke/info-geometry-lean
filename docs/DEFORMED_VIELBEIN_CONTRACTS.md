# Deformed vielbeins: exact algebra and connection contracts

## Provenance and acceptance boundary

The source intake is preserved verbatim in
[`integrations/deformed-vielbein/intake-20261204.md`](../integrations/deformed-vielbein/intake-20261204.md).
It was supplied as `Pasted text(20261204-141905).txt` on 2026-12-04. Its
25,367 bytes have SHA-256
`ad8e066c3d63f740395f02e6b1e6e7f1ec4d3f882d42bd97f95ce99d8a36fea7`.
The implementation starts from repository revision
`e2aa23c786c63c8992e8936346ed5f7782e4e164`.

This contract extracts mathematical statements from that intake and records
their actual carriers and hypotheses. Its twelve narrative nodes are not a
proof of the physical interpretations assigned to them. The dependency table
below concerns the Lean declarations actually used.

At the opening checkpoint, the eight new mathematical owners have complete
proof source and independent semantic review. Native elaboration, the owned
declaration axiom audit, and aggregate repository validation are separate
acceptance gates. A draft publication is not a kernel certificate. Current CI
results and exact head commits are recorded on the pull request.

The environment remains Lean `v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Neither pin is changed.

## Claim ledger

| Intake claim | Exact contract or correction | Owner / status |
| --- | --- | --- |
| A deformed frame must be anholonomic, and torsion is the coordinate obstruction | A weighted derivation commutator retains derivatives of coefficients, the base commutator, and a second-order coefficient commutator. Native connection torsion changes with the alternating part of the added one-form. A nontrivial coordinate Jacobian can remain holonomic. | `WeightedDerivationCriterion`, `DeformedConnectionTorsion`; complete proof candidates |
| Any nonzero frame commutator forces a nonscalar Dirac square | The finite tensor formula retains the entire contracted defect. A faithful real two-involution model has a coefficient-only square **iff** its two coefficient operators commute. | `CoefficientTensor`, `RealSpinObstruction`; complete proof candidates |
| Star contraction automatically produces a symplectic or Kähler structure | Star-fixed reference weights give a Hermitian contraction. The symmetric and skew entries have opposite star parities. Closedness, nondegeneracy and an integrable complex structure are additional requirements. | `DeformedFrameForms`; algebraic split only |
| Inversion requires quasideterminants | Finite nilpotence of the ordered relative defect constructs an actual native unit with a finite ordered inverse formula. | `NilpotentFrameInverse`; no determinant hypothesis |
| Every Lorentz coefficient bracket generates both scalar and pseudoscalar fields | Repeating one orthogonal Clifford plane gives the exact scalar factor. Two planes with zero cross pairings give their ordered four-vector product. Neither identity proves simultaneous nonvanishing. | `CoefficientBivectorChannels`; two separate identities |
| A Drinfeld twist cancels the ordinary star-commutator obstruction | Twisted covariance and ordinary star-gauge closure are different assertions. A twist alone supplies no algebraic cancellation theorem. | Corrected interpretation; no such theorem introduced |
| Scalar and pseudoscalar connection channels are additional vierbein components | In the cited noncommutative-gravity model, connection/gauge-parameter extensions use scalar and pseudoscalar channels; the vierbein extension uses the axial-vector channel. | Source correction; not a new field-equation formalization |
| UCOM radial frames have transverse/radial scales | For the actual rank-one projector of a real unit vector, the finite matrix frame has exact product, inverse, Gram and vector-action laws. | `RadialProjectorFrame`; finite matrix scope |
| A complex Gaussian inverse width is its position covariance, and a Lorentz boost multiplies its frame by gamma | Width, position covariance and precision frames require different conventions. A spacetime boost is not specified by a spatial matrix without a simultaneity/representation choice. | Conditional/open target; no false Gaussian dynamics theorem introduced |
| Arbitrary dressing creates new superalgebra defects | An algebra equivalence preserves products and anticommutators exactly. A different assertion needs a different, explicitly supplied map. | Reuse `Physics.DeformedSuperalgebraVielbeinBridge` |
| The twelve-node order proves the geometric and physical synthesis | The order and its labels are separate data. The existing finite-order owner is reused, without inferring geometric consequences from reachability. | Reuse `Canonical.ReductiveShearCausalPoset` |

## New mathematical owners

All paths below are under `lean/InfoGeometry/`.

### Ordered coefficient and Clifford factors

`OperatorAlgebra/CliffordDirac/CoefficientTensor.lean` works in native
associative rings and native algebra tensor products. In a common ring it
requires precisely the two cross commutations used by the products. In
`A ⊗[R] B`, tensor multiplication supplies those cross commutations while
allowing both factors to be noncommutative.

Its doubled identities are

\[
2\{xg,yh\}=\{x,y\}\{g,h\}+[x,y][g,h],\qquad
2[xg,yh]=\{x,y\}[g,h]+[x,y]\{g,h\}.
\]

The finite-sum versions retain every summand. Specialization to the native
`CliffordAlgebra Q` uses its polar-form identity. No inverse of two is needed;
the square statement is multiplied by four. This avoids silently making a
characteristic assumption or replacing operator coefficients by scalars.

`OperatorAlgebra/CliffordDirac/RealSpinObstruction.lean` uses the existing
`swapOp`, `gradingOp` and faithful componentwise `liftOp` on `A × A`. It proves

\[
\exists Z,\;(s\,\mathrm{lift}(X)+g\,\mathrm{lift}(Y))^2
 =\mathrm{lift}(Z)\quad\Longleftrightarrow\quad XY=YX.
\]

The witness uses the actual forward/backward matrix units in
`Matrix (Fin 2) (Fin 2) ℝ`, acting by faithful left multiplication. It excludes
the entire componentwise coefficient image. Both spin generators square to
one; this concrete result is a real two-involution model, not a new
representation theorem for Minkowski signature. The generic quadratic-form
tensor results have no such signature restriction.

`Clifford/CoefficientBivectorChannels.lean` combines the tensor bracket with
the existing `CliffordGA` plane-square theorem. For an orthogonal pair,
`(ι(u) * ι(v))²` is the scalar image of `-(Q u * Q v)`. Repeating that plane
therefore gives a scalar Clifford factor in the coefficient bracket.
Four cross orthogonality relations make two ordered planes commute and give
the ordered product `ι(u) * ι(v) * ι(w) * ι(z)` in the other bracket identity.
Grade-four purity additionally needs orthogonality within the pairs; a volume
interpretation needs an appropriate oriented nondegenerate four-frame.
A closed witness reuses the actual positive coordinate generators of
`ThreeDHurwitz` in real `Cl(3,0)`: their ordered plane squares to `-1`, while
commutation would force square `1`. This specializes to that concrete form;
it does not assert noncommutativity for every quadratic form.

### Ordered frame contraction and actual invertibility

`OperatorAlgebra/DeformedFrameForms.lean` extends `FiniteOperatorFrame` on
rectangular native matrices over an arbitrary associative star ring. It proves
the complete expansion of `(S+D) H (S+D)ᴴ`, its exact quadratic remainder after
vanishing first variation, and right fiber invariance under `U H Uᴴ = H`.

For self-adjoint entries and reference diagonal weights commuting with them,
the transpose defect is the contracted coefficient-commutator sum. Symmetry
is equivalent to that **whole sum** vanishing. Star-fixed weights give
Hermitian symmetry without requiring every entry to be self-adjoint. Rational
scalar multiplication supplies the normalized half split; normalized star
parity explicitly requires `StarModule ℚ B`.

In addition to a rectangular witness, the file constructs the native unit

\[
E=\begin{pmatrix}1&A\\0&B\end{pmatrix},\qquad
E^{-1}=\begin{pmatrix}1&-AB\\0&B\end{pmatrix},\qquad
A=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\quad
B=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
\]

Every block of `E` is self-adjoint. Its Gram off-diagonals are `AB` and `BA`,
and their inequality is proved by a real matrix entry calculation. Thus the
counterexample also satisfies actual square-frame invertibility. It has two
by two blocks in the full real two by two coefficient matrix algebra. Two
further theorems identify the noncommuting coefficient pair with the actual
entries of this unit and show `E * Eᴴ ≠ Eᴴ * E`; the latter compares the
outer `(0,0)` blocks `2 * 1` and `1`.

`Algebra/NilpotentFrameInverse.lean` uses only native Units and finite
geometric-sum identities. From a reference `E₀ : Rˣ` and
`(E * E₀⁻¹ - 1)^m = 0`, it constructs a unit with value exactly `E` and inverse

\[
E_0^{-1}\sum_{k<m}\big((E_0-E)E_0^{-1}\big)^k.
\]

Both ordered inverse equations follow from the constructed native unit.
There is no assumed inverse of `E`, analytic convergence assumption, or
commutativity assumption on `R`.

### Differential operators and native connection torsion

`OperatorAlgebra/WeightedDerivationCriterion.lean` contains the folded weighted-frame results and reuses the established
noncommutative `OpDerivation`. Its finite frame is a native `Module.End`,
and its Leibniz defect is the sum of coefficient commutators acting on the
derivation values. It constructs a bundled frame derivation only after that
exact condition is proved. The two-direction commutator retains the terms
from derivatives of coefficients, noncommuting base derivations, and
noncommuting coefficients. These are differential operators on an algebra,
without an implicit identification with vector fields on a manifold.

`Geometry/DeformedConnectionTorsion.lean` instead uses Mathlib's actual
`CovariantDerivative I E (TangentSpace I)` on a finite-dimensional `C²`
manifold over the stated complete normed field/model space. In native
`addOneForm` argument order it proves

\[
T_{\nabla+A}(u,v)=T_\nabla(u,v)+A(v)(u)-A(u)(v).
\]

It proves pointwise and global torsion-preservation equivalences and the
exact symmetry criterion for preserving a torsion-free connection. The
argument uses native extended sections and the native torsion tensor; no
custom Cartan-law structure supplies the conclusion as an assumption.

### Radial finite matrix frame

`LinearAlgebra/RadialProjectorFrame.lean` defines `P = vecMulVec u u` for a
real vector with `dotProduct u u = 1`, and proves its idempotence. The frame
`F(a,b) = a • (1-P) + b • P` satisfies

\[
F(a,b)F(c,d)=F(ac,bd),\qquad
F(a,b)^T F(a,b)=a^2(1-P)+b^2P.
\]

Nonzero coefficients construct a native matrix unit with inverse
`F(a⁻¹,b⁻¹)`. Its action on the radial vector and on every orthogonal vector
is proved. The file does not identify this matrix result with a unitary
operator on a Hilbert space or a differentiated radial coordinate map.

## Established dependencies and reused owners

| Downstream owner | Actual upstream declarations / carrier |
| --- | --- |
| `CoefficientTensor` | Native tensor multiplication, finite sums and Clifford polar identity |
| `CoefficientBivectorChannels` | `CoefficientTensor.lie_tmul_of_commute`, native Clifford orthogonality, existing `CliffordGA` plane square |
| `RealSpinObstruction` | `LieJordanCliffordDouble` real product endomorphisms; `FiniteMatrixNoncommutativity` matrix units |
| `DeformedFrameForms` | `FiniteOperatorFrame.matrixMultiplier` and its native adjoint/contraction formulas |
| `WeightedDerivationCriterion` | `weighted_commutator_expansion`, `frameOperator`, `frameOperator_leibniz_iff`, and the established noncommutative `OpDerivation` |
| `NilpotentFrameInverse` | Native `Units.copy`, `mul_neg_geom_sum`, `geom_sum_mul_neg` |
| `RadialProjectorFrame` | Native outer products, matrix action, complementary idempotents and Units |
| `DeformedConnectionTorsion` | Native `CovariantDerivative.addOneForm`, `torsion_apply_eq_extend` and `FiberBundle.extend_apply_self` |

Existing `Geometry.AssociativeGaugeConnection`, `Geometry.AssociativeBianchi`
and `Geometry.CliffordConnectionCompatibility` already own the ordered
connection/curvature and compatibility statements, including retained base
commutators and coefficient derivatives. They are not redeclared here.
`Geometry.CurvedLorentzianKosmannFrame` has an actual two-dimensional curved
example; that dimension is not promoted to a general four-dimensional theory.

`Canonical.HestenesCliffordDimension` and `Canonical.HestenesEvenPauliEquiv`
already provide the real dimension/even-algebra equivalence in their stated
signature conventions. In particular, real dimension eight and complex
dimension four for the Pauli matrix algebra must not be conflated. The
current PR introduces no new equivalence between differently named
quadratic-form conventions.

Related existing owners also provide substantive Gaussian and graded-chart
infrastructure. `OperatorAlgebra.MatrixGaussianKernel` constructs native real
Gaussian kernels and identifies their covariance under positive-definite
precision hypotheses. `OperatorAlgebra.MatrixGaussianComposition` proves
the corresponding kernel composition and covariance transport.
`Geometry.RealSiegelSpace` and `GrandUnification.SiegelModuliSpace` provide
their stated real and complex parameter carriers. `Algebra.BlockSchurFactorization`
owns actual ordered matrix factorization, and
`SuperGrassmannian.GradedGraphChart.graphChartEquiv` supplies an algebraic
chart equivalence. The open targets below concern the additional maps and
analytic/geometric conclusions proposed by this intake; they are not claims
that these subjects are absent across the repository.

## Interpretation corrections and open targets

The gauge-field distinction follows the primary construction of
[Aschieri and Castellani, arXiv:0902.3817](https://arxiv.org/abs/0902.3817),
section 4.1, equations (4.47)–(4.49). That construction already uses a
Drinfeld twist and still extends the Lorentz star-gauge algebra. The scalar
and pseudoscalar components occur in the connection and gauge parameter;
the extra vierbein component is axial-vector. These facts motivate the
separate algebraic channels; they are not consequences of the new Lean
theorems about a physical action or gauge dynamics.

For UCOM, [Feldmeier et al., arXiv:nucl-th/9709038](https://arxiv.org/abs/nucl-th/9709038),
equations (51)–(58), specify the radial transformation and its Jacobian
factor. Proving its Hilbert-space unitarity, differentiated Jacobian,
operator conjugation and transformed kinetic energy requires those actual
analytic constructions. A radial diffeomorphism is itself a coordinate
change, so its existence does not establish anholonomy.

For Gaussian widths, [Ohsawa and Tronci, arXiv:1611.04081](https://arxiv.org/abs/1611.04081)
distinguish the Siegel parameter from the covariance, including its
normalization. In the intake's convention
`ψ(x) ∝ exp(-xᵀ A x / 2)`, position covariance uses
`(Re A)⁻¹ / 2`, when the Gaussian is normalizable. A real spatial linear map
`T` would transform a covariance by `T C Tᵀ`; a claimed Lorentz wavepacket
law additionally needs a spacetime/representation construction. No such law
is inferred from the radial matrix module.

Supermanifold atlases, their Berezinian transition laws, a general
coordinate-integrability theorem, analytic UCOM/FMD dynamics and a
noncommutative gravity action remain explicit open targets. Existing native
superalgebra transport is reused only at its actual algebra-equivalence
scope. None of these open targets is encoded as an axiom, a proof field,
or a placeholder theorem.

## Verification route

The new workflow `.github/workflows/deformed-vielbein.yml` fetches the exact
PR head, derives the full selected source closure, and hydrates only its
pinned native Mathlib import closure. It uses the maintained shared-lock
checker with one Lean worker and warnings as errors for every new owner.

`tools/quality/DeformedVielbeinDeclarationAudit.lean` inspects every
declaration owned by the eight mathematical modules, including generated
declarations. It rejects custom axioms, unsafe/partial declarations and
transitive axioms outside `propext`, `Classical.choice`, and `Quot.sound`.
The workflow verifies exact source/tool hashes, pins, owner coverage and
compile order, and preserves logs and manifests on failure as well as success.

The scoped checker carries the already-reviewed syntax repair, exact selected
owner handling and explicit worker-count control. The existing post-build
gate routes the new audit without weakening its classification rules.
Owner imports are registered in the existing umbrella modules.

The staged source gate's exact-text import memo is bounded to 128 entries.
Eviction causes reparsing through the same parser. The regression suite checks
parsing and worklist preservation through eviction, and requires rejection of
both modified and missing leaves in a 130-node import chain. The existing
source/index integrity checks and complete import traversal still run. The
workflow runs the complete gate regression file using the repository's existing
`pytest==8.3.5` test-runner pin.

The staged source gate, this scoped kernel/axiom check, and the full
repository/pre-push gate have different scopes. Their results must be
reported separately. No complete-repository certificate is asserted here.

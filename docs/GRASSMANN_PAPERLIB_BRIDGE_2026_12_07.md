# Grassmann projector geometry and the native Peirce bridge

## Source and revision scope

Intake: [GitHub code search for `grassmann` in `google-deepmind/formal-papers`](https://github.com/search?q=repo%3Agoogle-deepmind%2Fformal-papers+grassmann&type=code).

This is a targeted source audit and a native Lean implementation, not an exhaustive audit of every keyword match.

- External source: `google-deepmind/formal-papers`, commit `c28811be418dce558b225fd513bc3756df808472`.
- Implementation base: `nickgou-nuke/info-geometry-lean`, published `main` at `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Local checkout: the changes are applied in the current `main` worktree; the historical draft branch name is not the current local branch.
- Native toolchain: Lean `v4.34.1`; Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- External toolchain: Lean `v4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, with PaperLib and TauCeti dependencies.

No native dependency pin was changed. The new source does not import PaperLib or TauCeti.

## Main mathematical finding

For a real symmetric idempotent matrix `P`, put

\[
T_P=\{H:H^T=H,\ PH+HP=H\},\qquad
\operatorname{sym}(X)=\frac{X+X^T}{2}.
\]

The orthogonal projection with respect to the Frobenius pairing is

\[
\Pi_P(X)=[P,[P,\operatorname{sym}(X)]]
=P\operatorname{sym}(X)(1-P)+(1-P)\operatorname{sym}(X)P.
\]

The final expression is exactly the repository's existing Peirce `oddPart`, applied after symmetrization. Its generic ring algebra already existed. The useful addition constructs the real symmetric carrier as a native `Submodule`, proves that the projection has precisely this range, supplies Mathlib's native `LinearMap.IsProj` predicate, and proves Frobenius trace orthogonality.

Symmetrization matters: the Peirce odd part of an arbitrary matrix need not be symmetric. Without it, the target is the larger space of all off-diagonal matrices.

## External source map

All external links below are pinned to the inspected revision.

| Source | Relevant content and boundary |
|---|---|
| [GrassmannProjector.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Geometry/Manifold/GrassmannProjector.lean) | Real symmetric rank-`r` projector set; tangent submodule; double-commutator orthogonal projection; gradient and Hessian formulas; exact quadratic secant remainder. |
| [GrassmannSubmersion.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Geometry/Manifold/GrassmannSubmersion.lean) | Actual smooth embedded submanifold construction, dimension `r*(n-r)`, and smooth surjective Stiefel-to-Grassmann submersion. This exceeds the scope of the new native algebraic bridge. |
| [GrassmannMultiplier.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Analysis/Matrix/GrassmannMultiplier.lean) | `P_X=X*Xᵀ`, chordal projector distance, singular-value bounds, Rayleigh–Stiefel maximization, and multiplier equal to negative Peirce odd part. |
| [GrassmannDistance.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Analysis/InnerProductSpace/GrassmannDistance.lean) | Principal-angle distance between finite-dimensional subspaces, including different dimensions, and comparisons with projector differences. |
| [Grassmannian/Basic.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/LinearAlgebra/Grassmannian/Basic.lean) | Subspace Grassmannian and equivalence to native `Module.Grassmannian`; the native parameter is quotient rank, so `Gr(k,n)` corresponds to quotient rank `n-k`. |
| [Grassmannian/Graph.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/LinearAlgebra/Grassmannian/Graph.lean) | Incidence graphs of fixed-dimensional subspaces, stars/tops, finite-field counting, and maximal cliques. This is a separate combinatorial use of Grassmann geometry. |
| [GrassmannConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Algebra/Superalgebra/GrassmannConjecture.lean) | Exterior-algebra gradings, invariance and base cases of the homogeneous-grading conjecture, and a sheared-grading example. The general conjecture is stated, not proved. |
| [GrassmannFourier.lean](https://github.com/google-deepmind/formal-papers/blob/c28811be418dce558b225fd513bc3756df808472/PaperLib/Algebra/Superalgebra/Supermatrix/GrassmannFourier.lean) | Complex-valued Schwartz superfunctions and Berezin/Fourier identities; these are not immediately a real internal-phase implementation. |

The first three files were reviewed at definition and proof-body level. None introduces direct `axiom`, `megatheorem`, `sorry`, `admit`, `native_decide`, or `unsafe` declarations in the inspected text. Their complete imported axiom closure was not compiled or certified in this task. PaperLib's own README explains its explicit megatheorem mechanism and the distinction between kernel checking and correct formal specification.

### External conventions

The matrix multiplier module uses the unnormalized projector Frobenius distance

\[
d(X,Y)=\|XX^T-YY^T\|_F,
\quad d^2=2r-2\|X^TY\|_F^2.
\]

It does not include a factor `1/sqrt(2)`. Its Stiefel multiplier is

\[
\Lambda(P,M)=-PM(1-P)-(1-P)MP=-\operatorname{odd}_P(M),
\]

so `M + Λ(P,M) = evenPart P M`. Calling this a Grassmann tangent projection requires a symmetric input or explicit symmetrization.

In `GrassmannSubmersion`, the local chart uses `(1+Bᵀ*B)⁻¹`. The proof supplies invertibility through positivity before applying the inverse identities. A custom certified-inverse structure is not used, but the relevant invertibility hypothesis is proved.

## Existing repository owners reused or compared

These owner mappings apply to the published implementation base.

| Owner | Exact declarations and scope |
|---|---|
| `Core/IdempotentCartan.lean` | `odd_eq_double_commutator`, `projection_laws`, `even_add_odd`: arbitrary associative ring, idempotency where needed. |
| `Core/IdempotentTangent.lean` | Namespace `InfoGeometry.Core.PeirceTangent`; `tangent_iff_diagonal_corners_zero`, `tangent_iff_adjoint_square_eq_self`, `tangent_eq_double_commutator`, `selfAdjoint_tangent_iff_exists_skewAdjoint_generator`. These already establish the generic tangent/generator algebra. |
| `Canonical/MatrixPeirceZorn/MatrixGeometry.lean` | Native full-complex-matrix tangent submodule, `LinearMap.IsProj`, and `range_odd_eq_tangentSpace`. It does not impose the new real symmetry condition. |
| `OperatorAlgebra/PeirceTraceGeometry.lean` | Adjoint compatibility, cyclic-trace orthogonality, and Peirce Pythagoras on complex matrices. |
| `Canonical/SouriauMetriplecticAttentionDissipator.lean` | `Delta_diss_orthogonal_projection`: generic star-ring double-commutator projection for a cyclic additive pairing. |
| `OperatorAlgebra/ProjectorCurvatureSplitting.lean` | Differentiated idempotency for Leibniz maps and two-direction curvature in the actual Peirce corners. |
| `OperatorAlgebra/PeirceCompressionCurvature.lean` | For tangent directions `H,J`, the antisymmetrized ordered compression is `P*(H*J-J*H)*P`. Generator-based formulas carry their separately proved sign. |
| `OperatorAlgebra/PeirceProjectedConnection.lean` | Actual native projected module and a connection whose curvature acts by left multiplication. |
| `Canonical/PluckerGrassmannKleinUnifiedSynthesis.lean` | `fullRankMatrix24QuotientEquivRealTwoPlane`, `realTwoPlaneEquivMathlibGrassmannian`, and `pluckerGrassmannKlein_pentagon_commutes`. An algebraic real `Gr(2,4)` comparison already exists. |

No new duplicate of the generic double-commutator theorem or the existing `Gr(2,4)` equivalence was needed.

## New theorem contract

### Arbitrary-ring secants

Carriers and hypotheses: `[Ring R]`, `p*q` is the actual noncommutative multiplication, `p*p=p`, `q*q=q`. No adjoint, inverse, dimension, or characteristic assumption is used.

With `δ=q-p` and `S=reflection p=2•p-1`, the new core declarations prove

\[
\operatorname{evenPart}_p(\delta)=-S\delta^2,
\qquad
\delta-\operatorname{oddPart}_p(\delta)=(1-2p)\delta^2.
\]

The additional tangent criterion is

\[
p\delta+\delta p=\delta\quad\Longleftrightarrow\quad\delta^2=0.
\]

Declarations:

- `InfoGeometry.Core.IdempotentCartan.evenPart_sub_idempotents_eq_reflection_mul_sq`
- `InfoGeometry.Core.IdempotentCartan.sub_oddPart_sub_idempotents_eq`
- `InfoGeometry.Core.PeirceTangent.sub_idempotents_tangent_iff_sq_eq_zero`

### Real symmetric tangent projection

Owner: `lean/InfoGeometry/Geometry/RealGrassmannTangent.lean`.

Carrier: `Matrix n n ℝ` for an arbitrary finite index type with decidable equality. The scalar module and matrix operations are the existing native Mathlib instances.

Definitions: `tangentSubspace`, `symmetrize`, `tangentProjection`.

Theorems establish:

1. The double-commutator formula using the existing Peirce owner.
2. Membership, fixing, and exact range of the native real tangent submodule.
3. `LinearMap.IsProj` and idempotence of the native linear map.
4. Preservation of pairing with every tangent vector:
   `trace ((tangentProjection P X)ᵀ * H) = trace (Xᵀ * H)`.
5. Residual orthogonality and the trace form of Frobenius Pythagoras.
6. The symmetric-projector specialization of the exact quadratic secant remainder.
7. Secant rigidity: `Q-P ∈ tangentSubspace P ↔ Q=P` for real idempotents. The membership assumption supplies symmetry of the secant, so the last result does not need to assume symmetry of `P` and `Q` separately.

The Frobenius pairing is written explicitly as `trace (Xᵀ * Y)`; no default matrix norm is silently identified with the Frobenius norm. No new global inner-product instance is installed. Equality with a separately bundled `Submodule.starProjection` is outside this implementation's scope.

## Geometric interpretation and limits

In a frame with `P=diag(I_r,0)`, a symmetric tangent has block form

\[
H=\begin{pmatrix}0&B\\B^T&0\end{pmatrix}.
\]

The two directed corners square to zero individually. Their sum generally does not:

\[
H^2=\begin{pmatrix}BB^T&0\\0&B^TB\end{pmatrix}.
\]

Thus a nonzero tangent direction can exist while no nonzero finite chord between orthogonal projectors is exactly tangent. The finite chord has the explicit quadratic normal correction above. These facts distinguish first-order directions, finite deformations, and the nilpotent individual Peirce corners.

The native bridge does not construct the rank-constrained smooth manifold, identify its manifold tangent bundle, port the Riemannian Hessian, or prove an infinite-dimensional operator-algebra limit. The current algebraic submodule is the one used by the external real Grassmann projector model. An identification with BKM/Fisher geometry, modular flow, Lorentzian geometry, or a physical field equation would require additional maps and hypotheses.

The new mathematical owner is imported by both `lean/InfoGeometry.lean` and `lean/InfoGeometry/All.lean`. The separate audit module is also available to the existing Lake submodule discovery.

## Validation record

Validation is performed in a separate package using the unchanged pinned dependency artifacts, under the repository's shared compiler lock. Its copied source files are checked against the edited owner files before acceptance.

The prerequisite closure is `IdempotencyDefect`, `FiniteSpinAlgebra`, `PeirceDecomposition`, `IdempotentCartan`, and `IdempotentTangent`. These five files have passed native Lean elaboration, including the three newly added arbitrary-ring theorems.

The real-matrix owner and its audit module also passed native Lean elaboration with no final warnings. The audit prints dependencies for eighteen selected definitions and theorems. All three new arbitrary-ring results depend only on `propext`; the real-matrix declarations depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The exact command driver used `tools.infra.run_locked_lean.execute_locked_lean` with the isolated package as `root`, the repository-wide exclusive compiler lock, and private `.olean` output paths. It checked the five prerequisites above, then:

```text
InfoGeometry.Geometry.RealGrassmannTangent
InfoGeometry.Geometry.RealGrassmannTangentAudit
```

The copied sources of all seven checked modules were byte-identical to their final owner files. The staged mathematical source gate also passed:

```bash
python3 tools/quality/proof_proxy_staged_gate.py --strict \
  lean/InfoGeometry/Core/IdempotentCartan.lean \
  lean/InfoGeometry/Core/IdempotentTangent.lean \
  lean/InfoGeometry/Geometry/RealGrassmannTangent.lean \
  lean/InfoGeometry/Geometry/RealGrassmannTangentAudit.lean
```

Result for the four owner files above: `proof_proxy_staged_gate: ok`. A broader invocation that included the two umbrella entrypoints did not pass: it reported staged-versus-worktree mismatches across unrelated pre-existing changes in the dirty checkout. Therefore this record does not claim that the full staged-source gate passed. `git diff --cached --check` passed for the task-owned files. Independent semantic review approved the formulas, hypotheses, real carrier, trace interpretation, and documented boundaries.

An additional targeted Lake invocation completed in the isolated verification package:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail \
  InfoGeometry.Geometry.RealGrassmannTangentAudit
```

After waiting for the separately active build to release the shared compiler lock, this invocation acquired the lock and completed successfully: `Build completed successfully (3100 jobs)`, exit code `0`. The target rebuilt all seven repository modules listed above against the pinned dependencies; the job count includes the existing dependency graph and does not mean every dependency was rebuilt. The `--wfail` run reported no warnings, and the audit again confirmed the foundational axiom sets recorded above. The wrapper released the shared compiler lock normally.

The seven direct native file checks, the targeted Lake dependency build, the declaration-axiom audit, and the owner-scoped strict staged-source gate are separate observed results. A subsequent aggregate build of `InfoGeometry` and `InfoGeometry.All` was started; it has reported errors in unrelated existing modules and has not yet reached a terminal result. No passing whole-repository build or complete root-aggregator compilation is claimed.

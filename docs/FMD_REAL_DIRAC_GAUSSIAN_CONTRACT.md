# FMD real Dirac, energy and Gaussian candidate contract

Date: 2026-12-04. Base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.

**Publication classification: draft candidate; native acceptance pending.**
The four complete Lean source candidates were recovered byte for byte from the
2026-12-03 session. Their identity is evidence of recovery, not evidence that
Lean has accepted their proofs. No successful kernel check, transitive axiom
audit or compiler-derived declaration DAG for these four owners is claimed by
this contract. The current machine-readable disposition is in
`docs/contracts/fmd-real-dirac-gaussian-status.json`.
The independent source audit and final QA record are
`docs/contracts/fmd-real-dirac-gaussian-audit.md` and
`docs/contracts/fmd-real-dirac-gaussian-qa.md`.

Two source clarifications preserve the mathematical claims: the Dirac owner
directly imports its already used noncommutativity witness, and the examples
owner places an existing scalar helper's type on one line so the screener
recognizes its scalar scope. The
recovery hashes remain in the audit record; the status record binds the final
publication hashes. No mathematical hypothesis or proof step is removed.

## Provenance and intent

The user's original intake is preserved verbatim in
`docs/intake/FMD_DIRAC_GAUSSIAN_20261203.txt` (28,080 bytes, SHA256
`d2d61e3e28d549df4f4551b768e5cd9997021359d798cb520d67f483c86cb0c5`).
It was recovered on December 4 from an identical tracked intake in another
checkout; the digest matches the original attachment record. It is input
material, including unsupported interpretations, not a proof certificate.

The user authorized publication after being told that native verification had
not completed. The draft preserves the candidate and outstanding obligations.
It does not mark the branch release-ready or authorize a merge into `main`.

The formal intent envelope is `docs/contracts/fmd-real-dirac-gaussian.json`.
The scope is finite real matrix algebra, bounded real Hilbert-space operators,
and the existing native Gaussian measure owner. The request's Fisher/BKM/gravity
language does not supply an identification between those mathematical objects.

## Candidate claim ledger

All statements in this section describe the exact intended Lean propositions;
their native acceptance remains pending until the recorded gates succeed.

### 1. Ordered Dirac factorization

Owner: `InfoGeometry.Physics.FMDDiracFactorization`.

The carrier is the existing real `8 × 8` Daviau representation `Mat8R`, with
`gammaR` and its full Clifford anticommutator of signature `(+---)`. Set
`D = p₀ γ₀ + p₁ γ₁ + p₂ γ₂ + p₃ γ₃`. The target equations are

\[
D^2=(p_0^2-p_1^2-p_2^2-p_3^2)I,
\qquad
(D-\mu I)(D+\mu I)=(p_0^2-p_1^2-p_2^2-p_3^2-\mu^2)I.
\]

The same-sign square has the explicit residual
`2 μ² I - 2 μ D`. The scalar `μ` denotes the entire mass coefficient.
This module does not construct an intertwiner with the separately owned Weyl
representation.

For `S,M,T` in an arbitrary associative ring, the Lévy–Leblond block keeps
the complete ordered square:

\[
\begin{pmatrix}S&-M\\T&-S\end{pmatrix}^{\!2}
=\begin{pmatrix}S^2-MT&MS-SM\\TS-ST&S^2-TM\end{pmatrix}.
\]

Equality to the repeated diagonal `diag(S²-MT,S²-MT)` is equivalent to all
three commutation conditions `Commute M S`, `Commute T S`, and `Commute M T`.
On `Module.End ℝ V`, specializing `M=(2m)I` leaves the actual temporal-spatial
commutator `TS-ST`; the repeated diagonal is equivalent to `Commute T S`.
The further identification `S²=P` remains an explicit hypothesis. Existing
noncommuting real matrix units obstruct unconditional factorization for every
scalar mass.

Reused owners: `Clifford.DaviauRealDirac8x8`,
`OperatorAlgebra.FreedGradedCalculus`, `Algebra.SupermatrixKoszul`, and
`OperatorAlgebra.FiniteMatrixNoncommutativeWitness`.

### 2. Mean energy, RMS and genuine compression

Owner: `InfoGeometry.Physics.FMDVariationalEnergy`.

The carrier is a real inner-product space and an actual bounded continuous
linear map `H : E →L[ℝ] E`. For `ψ ≠ 0`, set `μ = meanEnergy H ψ`, Mathlib's
native Rayleigh quotient; the second moment uses the actual composition `H.comp H`.
Variance is the normalized squared norm of `H ψ - μ ψ`. For symmetric `H`,

\[
\operatorname{Var}_\psi(H)
=\frac{\langle\psi,H^2\psi\rangle}{\|\psi\|^2}-\mu^2,
\qquad |\mu|\leq\sqrt{\langle H^2\rangle_\psi}.
\]

The zero-variance and equality criteria are exactly `H ψ = μ ψ`.
Equality of RMS with signed mean energy additionally requires `0 ≤ μ`.
Non-eigenvectors with nonnegative mean give the stated strict mean/RMS gap.

Compression uses the existing actual adjoint construction `V† H V` for a
linear isometry `V : E →ₗᵢ[ℝ] F`. Completeness is required in that section.
The candidates transport symmetry, quadratic lower bounds on the range of
`V`, the native Loewner inequality, and the Rayleigh quotient. They do not
assume the compression law as a structure field. A lower bound on the range
is an explicit premise, not a newly established no-pair stability theorem.

Reused owners: `OperatorAlgebra.IsometricCompression`,
`Analysis.RealOperatorGapCentering`, and native Rayleigh/positive-operator
Mathlib APIs through their actual imports.

### 3. Anisotropic covariance, precision and the existing Fisher form

Owner: `InfoGeometry.Physics.FMDGaussianWidth`.

For a finite real vector `β`, write `q=βᵀβ` and `R=ββᵀ`. Define actual matrices

\[
C=a(I-R),\qquad P=a^{-1}\bigl(I+(1-q)^{-1}R\bigr).
\]

Both products `CP=I` and `PC=I` precede identifying Mathlib's actual matrix
inverses. Their hypotheses are `a ≠ 0` and `q ≠ 1`. Positive definiteness
requires `a > 0` and `q < 1`. The covariance correction is exactly `-a R`.
For arbitrary real vectors `u,v`, the covariance bilinear form is
`a (uᵀv - (uᵀβ)(βᵀv))`. Longitudinal and transverse eigenvalues are
`a(1-q)` and `a`; a nonzero axial contraction in dimension three is not a
scalar matrix.

The native measure statement applies the existing `gaussianKernel` and
`ProbabilityTheory.covarianceBilin` to the certified precision. This is a
statement about that actual Gaussian measure. The family `C=a(I-R)` is
stipulated here: no Lorentz boost, squeeze map or pushforward construction is
provided by this module.

The Fisher candidate evaluates the already defined matrix trace form with
the certified covariance inverse:

\[
g_C(R,R)=\tfrac12\bigl(a^{-1}(1-q)^{-1}\bigr)^2q^2.
\]

Its source uses `MatrixSymmetricCone.fisherRaoMetric`; it does not derive that
definition from a likelihood score, identify it with a BKM quantum metric,
or establish gravitational dynamics.

For the convention `ψ(x)=exp(-xᵀ W x / 2)` with `W=P/2+iQ`, Born probability
precision is `P=2 Re W`. The existing real Siegel carrier receives the pair
`(-Q,P/2)`, with symmetric `Q` and positive `P/2`. This is a real coordinate
construction, not a new complex wavefunction or an `L²` spinor construction.

Reused owners: `OperatorAlgebra.MatrixGaussianKernel`,
`Architecture.MatrixSymmetricConeFisherRao`, and `Geometry.RealSiegelSpace`.

### 4. Explicit native examples

Owner: `InfoGeometry.Physics.FMDExamples`.

On `EuclideanSpace ℝ (Fin 2)`, `H=diag(1,3)` and `ψ=(1,1)` give mean `2`,
second moment `5`, variance `1`, and `2 < √5`, with an explicit symmetric
operator and quadratic lower bound. This exhibits different functional
values; it does not prove that the two functionals have different minimizers.

For `a=1`, `β=(1/2,0,0)`, the matrices are
`C=diag(3/4,1,1)` and `P=diag(4/3,1,1)`. The examples retain positivity,
both inverse products, genuine native Gaussian covariances `3/4,1,0`,
longitudinal Fisher value `1/18`, and Siegel imaginary coordinate
`diag(2/3,1/2,1/2)`.

## Intake graph and proof dependencies

`scripts/check_fmd_intake_poset.py` exhausts all 4,096 subsets of the supplied
twelve-node graph. The graph has 19 covers, greatest element 11, width 4 and
unique maximum antichain `{3,4,5,6}`. Its target antichain counts by size are
`1,12,17,5,1`. Minimal upper bounds of `(1,2)` are `{4,5}`, and of `(4,5)` are
`{8,10}`. The join of `(9,10)` is 11, but their maximal common lower bounds
are `{3,4,5}`, so they have no meet. Maximal chains have 4 or 5 edges, which
precludes a grading. Explicit internally disjoint paths provide a `K₃,₃`
subdivision in the undirected Hasse graph.

These are finite computational targets, whose current run status is recorded
separately. They do not constitute a Lean proof or an order of physical causes.

The four-module declaration audit instead reads constant dependencies from
checked types and values, including generated declarations. After a successful
audit, `tools/quality/operator_geometry_dependency_order.py` can produce the
actual declaration partial order and Hasse edges. Until that audit runs, no
compiler-derived dependency order for these candidates is claimed.

## Verification surface and recovery

The pinned environment remains Lean `4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Source digests are recorded in the
status JSON. No toolchain or dependency pin is changed.

`tools/quality/FMDDeclarationAudit.lean` audits every declaration owned by the
four FMD modules. It rejects unsafe or partial declarations, local axioms and
transitive axioms outside `propext`, `Classical.choice`, and `Quot.sound`.
The output validator requires the exact four owners, complete declaration
coverage and consistent owned dependency edges.

The maintained checker had an incomplete `subprocess.check_output` call and
used the default owner constant during a custom-owner baseline comparison.
The two-line repair restores parsing and uses the selected `owners` list.
It preserves the dependency baseline, source hashes and axiom controls.

For reproduction, set `FMD_LEAN` to the pinned native executable and
`FMD_MATHLIB` to a clean checkout at the pinned revision with its native cache.
Run the following from the repository root; the checker holds the maintained
global lock while invoking Lean:

```bash
LEAN_NUM_THREADS=1 python3 tools/quality/check_operator_geometry.py \
  --lean "$FMD_LEAN" --mathlib "$FMD_MATHLIB" \
  --base-ref e2aa23c786c63c8992e8936346ed5f7782e4e164 \
  --work-dir /tmp/fmd-native-verification \
  --owner InfoGeometry.Physics.FMDDiracFactorization \
  --owner InfoGeometry.Physics.FMDVariationalEnergy \
  --owner InfoGeometry.Physics.FMDGaussianWidth \
  --owner InfoGeometry.Physics.FMDExamples \
  --audit --audit-source tools/quality/FMDDeclarationAudit.lean \
  --owner-warnings-as-errors --incremental
python3 tools/quality/operator_geometry_dependency_order.py \
  /tmp/fmd-native-verification/declaration-audit.jsonl \
  /tmp/fmd-native-verification/dependency-order.json
```

The recursively selected closure contains 24 repository modules. Success of
this command certifies that selected closure and four-owner audit only.
The dedicated `.github/workflows/fmd-real-dirac-gaussian.yml` applies that
four-owner audit to the exact PR head with warnings treated as errors, checks
the pinned environment, and retains native logs and source manifests. Its
presence is not evidence that a workflow run has succeeded.
`InfoGeometry.All` receives the four imports, but its much larger umbrella
build and the root-package/pre-push gate are separate outstanding obligations.
The new audit source also needs explicit routing in the root post-build gate
before ordinary pre-push acceptance can be claimed.

Tracked hooks are installed for the publication checkout. The staged proof
gate is distinct from native verification. Publication uses the user's
authorization to publish the disclosed unaccepted draft; neither the
pre-push/native gate nor release acceptance is reported as passed.

The staged source gate still reports one T16 witness-recognition finding in
the Dirac owner. Its source analysis sees endomorphism products but infers no
matrix carrier from the imported matrix-unit constants, so its direct-import
witness search has an empty carrier set. The actual matrix-unit witness is
present and independently reviewed; this is not a recorded source-gate pass.
A proposed `Matrix.mul` spelling was rejected after pinned-source inspection
found no such declaration, and was reverted before publication. The native
infix product and previously reviewed proof are retained. The draft is
published through the authorized GitHub API route with this blocker recorded;
no local commit/pre-commit or pre-push success is claimed.

## Open obligations

- Fresh native elaboration of every selected module, warnings-as-errors on all
  four owners, and a complete transitive axiom audit.
- Independently rerun decisive native gates against the exact published source
  before mathematical acceptance; extract the declaration order from that run.
- Root umbrella integration and normal pre-push routing/validation.
- Resolve the staged source screener's carrier-recognition limitation without
  weakening its checks or introducing a nonexistent native API.
- Any equivalence of the Daviau and Weyl representations used here.
- Differential operator domains, unbounded self-adjoint Dirac operators,
  interacting FMD Hamiltonians, no-pair spectral bounds and variational stability.
- A Lorentz/symplectic pushforward realizing the contracted covariance family,
  full spinor wavepacket closure, or nonlinear radial UCOM closure and its
  Jacobian/cluster-expansion obligations.
- A likelihood-score derivation of the Fisher trace form, a BKM identification,
  or a theorem connecting these objects to gravitational equations.

The candidate does not silently replace any of these obligations by a scalar
surrogate, assumed proof field, conditional law presented as unconditional,
or computation presented as kernel verification.

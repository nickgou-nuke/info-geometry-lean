# Craik–Criminale waves: real operator and ODE bridge

## Source and theorem contract

Intake: [Matei P. Coiculescu's guest post on Tao's blog, 23 November 2026](https://terrytao.wordpress.com/2026/11/23/finite-time-singularity-formation-for-the-three-dimensional-euler-equations/), explaining [Alpöge–Buckmaster–Coiculescu, arXiv:2611.26772v1](https://arxiv.org/abs/2611.26772v1).

Repository base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The pinned environment is Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`; this work does not change those pins.

The mathematical carrier is a real Hilbert space `E`, with native Mathlib
continuous linear endomorphisms `E →L[ℝ] E`, adjoints, rank-one operators,
inner products, and derivatives. Finite dimension is required only where a
finite-dimensional trace is used. Every new construction has real scalars.

For `D : E →L[ℝ] E`, nonzero wave vector `k`, and amplitude `a`, the proposed
ODE is

\[
 k'=-D^\dagger k,\qquad
 a'=-Da+p k,\qquad
 p=2\langle k,Da\rangle/\|k\|^2.
\]

The source assumes transversality `⟪k,a⟫ = 0`. The pressure coefficient is
chosen so that the ODE preserves this pairing. The rank-one operator is
`N = InnerProductSpace.rankOne ℝ a k`, acting by
`N x = ⟪k,x⟫ • a`; its native self-adjoint and skew-adjoint parts are the
strain and rotation operators.

| Claim | Formal scope | Extra hypotheses |
|---|---|---|
| Pairing derivative is zero | Native `HasDerivAt` from the two ODE derivatives | `k ≠ 0` |
| Pairing is conserved | Connected interval, native mean-value theorem | ODE at every time, nonzero `k` |
| Amplitude squared-norm derivative | Native `HasDerivAt` | Transversality |
| `N² = 0` and trace zero | Real rank-one operator algebra | Transversality; finite dimension for trace |
| Strain and rotation anticommute; their squares cancel | Full real operator algebra | Transversality |
| Rank-one curve derivative and Riccati cancellation | Native `HasDerivAt`; both ordered products `DN` and `ND` retained | Transversality for Riccati cancellation |
| Rank-one wave spatial derivative and zero self-advection | Native Fréchet derivative | Scalar profile derivative; transversality |

`hasDerivAt_rankOne` proves that the actual operator-valued curve derivative
is `rankOne ℝ a' k + rankOne ℝ a k'`. The Craik–Criminale specialization
identifies it with `-D*N - N*D + p • rankOne ℝ k k`. The separate algebraic
Riccati theorem allows an arbitrary operator `D'`; its interpretation as a
background derivative requires a corresponding `HasDerivAt` hypothesis.

## Existing owners reused and semantic boundaries

`InfoGeometry.Analysis.RankOneTrace` already owns rank-one composition, trace,
norm and nonvanishing. Its unused `FiniteSpinAlgebra` import is removed; its
theorem API is preserved. Native Mathlib `selfAdjointPart` and
`skewAdjointPart` supply the split, rather than a new matrix-only abstraction.

`Canonical/SquareZeroStrainRotation.square_zero_scaled_star_pair` already
owns the corresponding generic star-ring identity. The present specialized
rank-one proofs use native rank-one composition and adjoints directly and
give the additional explicit strain-square formula. Their light import
closure does not require the Moore–Penrose/Drazin owner graph.

The existing `Canonical/ArnoldBeltramiFlow`, `ArnoldBeltramiVolume`,
`ArnoldInformationGeometry`, and `SmoothDiffeomorphismDensityOrbit` connect a
concrete stationary Euler flow to volume preservation and the SDiff
stabilizer. Their current types do not construct the infinite-dimensional
Euler Riemannian metric or Jacobi boundary-value inverse. This bridge adds
local operator and ODE identities, not those missing analytic constructions.

## External formalization: provenance and exclusions

The authors provide [EulerBlowupPublic at
`fd3a1588967810b9abe42a1dcf46ee662d6434e2`](https://github.com/mcoiculescu/EulerBlowupPublic/tree/fd3a1588967810b9abe42a1dcf46ee662d6434e2).
Their `formalization/lean/TorusEuler/Statement.lean` uses actual real Euclidean
space, derivatives, Euler momentum/divergence equations, periodic lifts,
essential suprema and Lebesgue integrals. `MainTheorem.lean` projects the
existence part from `Paper.theorem_1_1`.

The authors report standard-axiom kernel checks, but their formalization
README explicitly says neither version has been human-reviewed. This task
does not independently certify their full proof. Their environment is Lean
4.34.0-rc2 / Mathlib `85e3a25e006c35636f0e53b0e9296caca2685bc0`, and their
Fourier infrastructure uses complexification internally. No dependency on
that external development is introduced here.

Unclosed analytic targets remain: localized waves on the torus, the pressure
profile bounds, the coercive endpoint Jacobi problem, WKB correction
estimates, multiscale convergence, and a finite-time singular solution.
Neither conserved volume nor a nilpotent instantaneous shear establishes
those targets. The external periodic Beale–Kato–Majda criterion is itself not
formalized in the authors' release; they report a direct proof of the curl
integral divergence instead.

## Precision notes

The frozen amplitude matrix has exact positive eigenvalue
`sqrt (2 * ν * (σ - ν))` and eigenvector proportional to
`(-sqrt (2 * ν / (σ - ν)), 1)` when `ν > 0` and `σ > ν`.
Replacing `σ - ν` by `σ` is an approximation, not an equality.

For an approximate flow with residual `R`, the Jacobi coefficient
`H♯ = (Hess p - ∇R) ∘ X` need not be self-adjoint. Coercivity constrains its
quadratic form, hence its symmetric part. No symmetry of `∇R` is assumed.

## Validation

The two new modules contain 27 named theorems and three definitions.
`Analysis/All.lean` exports them through the existing root import surface.
All seven existing declarations in `RankOneTrace` retain their types; three
unnecessary `simpa` uses were simplified to satisfy the current strict linter.

The three-owner closure passed direct Lean compilation with
`-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`.
This check used the pinned Lean 4.34.1 binary and Mathlib revision above.

The ordinary command

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Analysis.RankOneTrace
```

stopped with exit code 1 before source checking because the fresh root
checkout lacks `external_refs/Stacks/lakefile.toml`. The root workspace and
the exhaustive `Analysis/All` aggregate have not passed a build in this task.

For a reproducible scoped check, the new entry point reuses the repository's
maintained source-closure checker, dependency-pin validation, shared build
lock, declaration-wide axiom collector and isolated native Lake build:

```sh
python3 tools/quality/check_craik_criminale.py \
  --mathlib-root .lake/packages/mathlib \
  --output scratch/craik-criminale-verification
```

Independent semantic review passed on the frozen source. Independent QA on
28 November 2026 completed with status `ACCEPTED_WITH_LIMITED_SCOPE`:

| Module | Strict compilation | Warnings | Audited declarations |
|---|---|---:|---:|
| `InfoGeometry.Analysis.RankOneTrace` | Passed | 0 | 8 |
| `InfoGeometry.Analysis.CraikCriminaleDynamics` | Passed | 0 | 23 |
| `InfoGeometry.Analysis.CraikCriminaleShear` | Passed | 0 | 17 |
| Total | Passed | 0 | 48 |

The declaration-wide audit includes definitions, private declarations and
compiler-generated declarations. Its complete transitive axiom union is
`[propext, Classical.choice, Quot.sound]`. The constructivity scan found no
issues, and the isolated native Lake build completed successfully (2684
jobs). Dependency pins and clean transitive dependency checkouts were
verified; the live and copied source hashes remained identical throughout.
Static proof-integrity and vacuity checks also passed for all three owners.

The checked source SHA256 values are:

```text
RankOneTrace.lean
ffd7a3da84de8a3207fad7d998d61b83fdf7770b1be69dedda2b3c8796e5508e
CraikCriminaleDynamics.lean
afb717e615575bed61d79459652c83b6c60a6a85d5a4bb98e5bfce45ec88a3c6
CraikCriminaleShear.lean
080e786dad0f483c4b58ccf22184ea403585f74d382e0ba4c2815736c5be8f7d
```

The original local evidence was in `scratch/craik-criminale-qa-20261128/`,
principally `status.json`, `axioms.log`, and `lake-build.log`. That scratch
checkout was no longer available on 29 November 2026. The results above are
the completed 28 November checks recorded in the session; they are not a
claim of a fresh full build. All three recovered owner files match the
recorded SHA256 values exactly. The repository base and dependency pins are
unchanged.

The scoped checker certifies only the exact three-module closure and isolated
native Lake package. It does not substitute for the root build, an
`Analysis/All` aggregate build, an independent rebuild of the external Euler
formalization, or the publication gate.

## Publication preflight on 29 November 2026

The original local commit `485e5249d5e166f39675e660f2140354d6ffb259` was
not present on the remote, and its scratch checkout was no longer available.
The six-file change was recovered in a fresh independent checkout at the
same upstream base. All three mathematical owner files match the hashes
above byte for byte. The verification entry point was restored using the
same maintained checker and target list; this section records the recovery
without presenting historical logs as currently available files.

The maintained command `python3 tools/infra/ci_bootstrap.py paths --root .`
exited 1. Stacks, HomotopyHypothesis, and GIFT were uninitialized path
dependencies, and Atlas reported `untracked_path_dependency` as well as
missing configuration. The tracked InfoGeometryCore path passed.

The missing GIFT gitlink is
`e6f3c3ac2140c2324fb2ae029c32233e73aa5e92`. The recorded
`gift-framework/core` repository now redirects to `Arithmon/K7-Lean`, whose
exact-commit and Git-data object endpoints do not return that revision.
A bounded exact-SHA, fork-metadata, and maintained-reference search found
no faithful recovery source. The same unavailable revision is documented
in `docs/EPISTEMIC_GAP_IMPLEMENTATION_20261126.md`.

The bootstrap script records Atlas revision
`34ffed396f376454c1a9b297f3fd74c5c801fb50`, but the root tree contains neither
tracked sources nor a gitlink for its configured path. Hydrating that
revision alone does not repair the maintained provenance preflight.
No dependency pins, path configuration, or publication gates were changed.

### Observed local push-gate failure

The exact Lean 4.34.1 toolchain and the recorded Stacks, Homotopy and Atlas
revisions were subsequently restored. Stacks, Homotopy and InfoGeometryCore
passed the second path preflight; GIFT and Atlas retained the findings above.
That preflight is separate from the local push hook and is enforced by CI.

The unchanged `.githooks/pre-push` was invoked for the actual new-ref tuple
at recovered commit `c57640f3bd1cb36d8857dbb3b1b90897dd5d1d2c`. Its selected
targets were `InfoGeometry.Analysis.All` and the three checked owner modules.
The run ended with exit code 1 after the 20 GB workspace exhausted capacity:
`resource exhausted (error code: 28, no space left on device)`.

The broad dependency work comes from existing full-Mathlib imports reachable
through `Analysis.All`. A bounded read-only traversal reached 436 repository
modules, and the pinned `Mathlib.lean` umbrella lists 8,531 module imports.
The failed run reached roughly 4,600 build jobs; that is progress, not an
acceptance certificate or the fixed total of the dependency closure.

The extracted compiler download archive was removed, and 27 tracked
diagnostic JSON/JSONL files were omitted only from the local checkout using
Git sparse-checkout. This recovered headroom without changing the committed
tree or removing Lean, build, gate or dependency sources. Existing `.lake`
artifacts were preserved. The full selected build and publication gate have
not passed; the prior three-owner QA remains the verified mathematical scope.

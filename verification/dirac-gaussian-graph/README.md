# Dirac / Gaussian / normalized graph verification

## Current acceptance status

This is a reviewable source change with **native acceptance pending**.
No new owner has yet passed the current Lean compilation or axiom audit.
The contract retains `pending_kernel_acceptance` until those checks finish.

| Check | Observed result |
|---|---|
| Independent semantic review of all three owners | PASS, with exact reviewed source hashes in `independent-reviews.json` |
| Deterministic 12-node poset enumeration | PASS; `intake-poset-result.json` and `poset-execution.json` |
| Reject disabled Python assertions | PASS; `python -O` exits nonzero before reporting success |
| First current native source-closure attempt | Failed in unchanged `Cl3ComplexMatrixProduct`, before any new owner; no compiler diagnostic was emitted |
| Current single-thread native continuation | Queued behind the shared build lock |
| Installed Git pre-commit gate | Attempted through `git commit`; the Python gate process was killed by the environment, and no commit was created |
| First dedicated GitHub Actions verification | Seven unchanged dependencies compiled freshly; three scalar proof failures in the Dirac owner; axiom audit not reached |
| First remote staged-hook replay | Failed before invoking hook because the disposable clone lacked the comparison base |
| First CI repair | Three scalar distributivity rewrites and explicit replay-ref fetch reviewed; fresh execution pending |
| Further source review | Preventive Gaussian scalar normalization and graph rewrite/instance repairs reviewed; native execution pending |
| Current whole-repository build / push gate | Not certified |

The numeric return code from the first Lean child was not exposed by the
original checker. An OOM cause is not established by that attempt. The checker
now reports the return code and supports an explicit positive `--lean-threads`
setting; neither change alters the proof or axiom acceptance conditions.

## Exact intended owner scope

In audit order:

1. `InfoGeometry.Canonical.DiracFactorizationContracts`
2. `InfoGeometry.Geometry.RealGaussianSqueeze`
3. `InfoGeometry.OperatorAlgebra.RealGraphNormalization`

The declaration audit uses actual module ownership, including generated and
private constants. Each owner must be nonempty. Every owned declaration must
be safe and total, with no local axiom and no transitive axiom beyond
`propext`, `Classical.choice`, and `Quot.sound`.

Warnings are errors for these three owners. A successful result would certify
this selected source closure, not every tracked file in the repository and
not the physical interpretation of the supplied nuclear model.

## Compiler and dependency pins

- Lean: `leanprover/lean4:v4.34.1`.
- Compiler commit: `5045d0056413266e57c625dcd7c365b10e377c52`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Repository source baseline: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.

No dependency or toolchain revision is changed.

## Independent remote verification

`.github/workflows/dirac-gaussian-graph.yml` fetches the exact PR head and
comparison base without initializing unrelated submodules. It obtains native
Mathlib artifacts for the exact 13-module selected closure, compiles all of
that closure freshly with one Lean thread, and runs the full owner axiom audit.
It does not use the local six-dependency cache described below.

The workflow also replays the actual `.githooks/pre-commit` in a disposable
clone. The worktree and index stay at the exact head tree while `HEAD` is
temporarily set to the comparison base. The complete base-to-head staged delta
is checked, including the changed `All.lean`. Empty Lean deltas, changed index
trees, nonzero returns and timeouts are failures. This is a staged source gate;
it is not a native compilation of all of `All.lean`.

The YAML, shell syntax and four embedded Python blocks were checked locally.
Those syntax checks are not a successful execution of the workflow.

The first remote run is recorded in `ci-first-run.json`. It established that
the seven unchanged Dirac dependencies compile in a fresh pinned environment.
It also disproved the earlier source-review assumption that the disposable
clone automatically retains the shallow comparison-base object. The repair
fetches and validates both refs explicitly. If the main native step fails,
sequential Gaussian and Graph diagnostic builds now expose remaining errors;
those probes cannot change the failing main result and are not axiom audits.

While the next CI run remained queued, a pinned-source review identified an
ambiguous inner graph matrix-vector rewrite and unused section instances. The
reviewed repair specifies that inner pair and uses declaration-local `omit`
scopes. Only the two unnormalized membership statements drop the unnecessary
finiteness of `q`; the normalized graph and orthogonal completion remain finite.
A single `smul_add` was also added to Gaussian product normalization. These
are preventive source repairs, not claims of observed Gaussian/Graph CI errors.

## Prior artifacts prepared for a local continuation

`cache-provenance/` preserves records from an earlier independent celestial
verification. Its `PASS` and declaration counts belong to that earlier task,
**not to this FMD change**.

Exactly six unchanged dependencies have been prepared for reuse:

- `InfoGeometry.Clifford.Cl3ComplexMatrixProduct`
- `InfoGeometry.Algebra.FiniteSpinAlgebra`
- `InfoGeometry.Clifford.GullDoranPseudoscalarBridge`
- `InfoGeometry.Canonical.OrientedPfaffianMatching`
- `InfoGeometry.Canonical.MajoranaPfaffian4`
- `InfoGeometry.Canonical.RealPauliPfaffianKernel`

For each, the current source, preserved source snapshot, prior source manifest,
prior successful result and prior checked-source record have identical hashes.
The prior nonincremental run completed successfully under the same compiler,
Mathlib and package pins. Its evidence records were rehashed and matched the
preserved independent review. The actual copied `.olean` byte hashes are
recorded in `cache-provenance/reuse.json`.

The original review hashes run records rather than `.olean` files; the latter
were measured at reuse time. This qualification is retained explicitly.
No new owner artifact was reused. The original successful checked-source
record was copied verbatim rather than synthesizing passing hashes.

Raw compiler logs are preserved byte for byte, including trailing whitespace
in inherited warning messages. No binary artifact is committed here.

## Reproduction command

With a clean Mathlib checkout and native artifacts at the pinned revision,
and the exact Lean executable, a fresh verification is:

```bash
python3 tools/quality/check_operator_geometry.py \
  --mathlib "$FMD_MATHLIB" \
  --lean "$FMD_LEAN" \
  --lean-threads 1 \
  --work-dir "$FMD_CHECK_DIR" \
  --owner InfoGeometry.Canonical.DiracFactorizationContracts \
  --owner InfoGeometry.Geometry.RealGaussianSqueeze \
  --owner InfoGeometry.OperatorAlgebra.RealGraphNormalization \
  --owner-warnings-as-errors \
  --audit \
  --audit-source lean/InfoGeometry/Canonical/DiracGaussianGraphDeclarationAudit.lean
```

The local continuation additionally uses `--incremental` only with the
verified prior artifacts described above. All selected owners are still
recompiled because `--owner-warnings-as-errors` forces their checks.

The pinned native `Mathlib.Data.Matrix.ColumnRowPartitioned` source exists
locally, but its compiled artifact was missing. A serialized one-thread build
of that exact native source is queued. No replacement definition or modified
Mathlib source is used.

The finite combinatorial witness is independently reproducible with:

```bash
python3 verification/dirac-gaussian-graph/check_intake_poset.py
```

It is a finite Python computation, not a Lean theorem and not a derivation of
the physical causal implications written on the intake's nodes.

## Mathematical and physical scope

The main report, `docs/RELATIVISTIC_FMD_FORMALIZATION.md`, explains the exact
noncommutative products, constructed CFC inverse square root, actual graph
projector and orthogonal completion, conditional Riccati block diagonalization,
real Gaussian precision transport and variance counterexample.

The work does not construct an unbounded Dirac Hamiltonian, prove a Riccati
solution exists, select a positive-energy spectral graph, establish general
no-pair stability, or prove that physical Lorentz boosts or nonlinear UCOM maps
preserve a single Gaussian family. Those are explicit remaining obligations.

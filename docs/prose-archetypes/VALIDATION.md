# Prose archetype compilation: verification record

Date: 14 December 2026.

## Accepted mathematical surface

This task adds five files on upstream base
`73513a3e99bd421f234506da4eb17d75121ac39b`. Four files own mathematics; the fifth
registers five exact claims in the pre-existing `TypedArchetype` system.

| New owner | Explicit theorems | Explicit definitions | Declarations in the joint development audit |
|---|---:|---:|---:|
| `Algebra.CliffordBivectorAction` | 10 | 3 | 17 |
| `Algebra.MajoranaSignatureObstruction` | 3 | 0 | 3 |
| `Geometry.BlochBallMetricComparison` | 25 | 4 | 45 |
| `Modular.KMSOrientationCounterexample` | 9 | 4 | 20 |
| `Epistemology.MajoranaProseArchetypes` | 0 | 5 | 19 |
| **Total** | **47** | **16** | **104** |

All owner names in this table have prefix `InfoGeometry.`. Explicit theorem
counts include useful intermediate lemmas. Audit counts additionally include
private and compiler-generated declarations; they are not counts of independent
mathematical discoveries.

The exact repository import closure contains eight modules: the five above,
`InfoGeometry.Algebra.FiniteSpinAlgebra`,
`InfoGeometry.NCG.NoncommutativeKMSModularState`, and
`InfoGeometry.Meta.ArchetypePipeline`. Other owner names in the claim ledgers
were source-inspected; they are not included in this new build claim.

## Environment and source identity

| Item | Exact value |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.34.1` |
| Native compiler commit | `5045d0056413266e57c625dcd7c365b10e377c52` |
| Mathlib revision | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Preserved intake SHA-256 | `c464d7308e7438b3a5983b86defb20bed5394e3ce7d583eaaecbf0d5633e6034` |
| Shared compiler lock | `/tmp/info-geometry-build.lock` |

Repository dependency and toolchain pins were preserved. Missing pinned cache
artifacts were obtained under the shared lock. Compilation, including the
independent QA checks, remained serialized under that lock. The user explicitly
chose to retain the queue when another task occupied it.

Each checker report records the source SHA-256 of every module, the complete
repository import closure, fingerprints incorporating imported sources, compiled
artifact hashes, and the verification helper hashes. The reports validate source
and dependency identity before and after the run. The new owner hashes are:

| Owner | SHA-256 |
|---|---|
| `CliffordBivectorAction` | `94cd47c8835eaf50a1a248b222a58e27b29378ae98e210b75adec2a37f142b3c` |
| `MajoranaSignatureObstruction` | `740164df93b011bf7922eb6f83ab5c6610a563e91420365da9e9049c92c01497` |
| `BlochBallMetricComparison` | `e02c15edce38949d6d837ad5f242ffd0e7fa4da3c69a5e380e412272e8f2c63d` |
| `KMSOrientationCounterexample` | `6b914ad16f4480bcae055a47b65b67268d4c9d28becf70b8097c85c7aeadbeac` |
| `MajoranaProseArchetypes` | `04dfd8cfacf83978be4fa2eab270c37bbdb0ba03ee8e392459dc1430eb32e8ea` |

## Native checks and independent acceptance

| Check | Result and scope |
|---|---|
| Development source-closure check | Passed all eight modules with zero warnings; complete five-owner axiom audit passed. Incremental reuse was source- and artifact-hash checked. |
| Independent core QA | Passed a fresh rebuild of all eight modules with zero warnings and no reused outputs. Independent acceptance covers Clifford, signature, KMS, and registry: 59 owned declarations. |
| Independent metric QA | Passed a fresh single-module rebuild with zero warnings and no reused outputs. All 29 explicit source declarations occur in its 59-declaration native audit. |
| Standard targeted Lake build | Passed with `--wfail`, exit 0. Eight repository modules compiled; the Lake dependency tally completed all 3,163 jobs. Source and all nine package identities were unchanged. |
| Declaration dependency export | Passed with zero warnings: 79 non-internal owner nodes and 8,702 direct constant references, keeping type/value references separate. Five registry audits report soundness. |
| Staged proof-proxy gate | Passed on the staged changes. |
| Semantic-content gate | Passed for all five new owners: zero findings, zero blocking findings. |
| Source-aware independent semantic review | Passed all four mathematical owners and the registry, with final source hashes. |

Generation, semantic audit, and acceptance were separate roles. The metric author
accepted the four non-metric owners; the Clifford author accepts the metric.
A third reviewer inspected all five files and the source-attribution ledger.

The native transitive axiom audit permits only:

```text
propext
Classical.choice
Quot.sound
```

Its observed union is exactly those three foundational axioms. The generated
audit enumerates all declarations owned by each selected module, including
private and generated declarations, and rejects other transitive axioms.
It does not rely on the registry's lighter audit alone.

The joint development audit reports 45 metric-owned declarations, while the
fresh metric-only audit reports 59 for exactly the same source hash. The
reviewer compared their declaration names: all 4 explicit definitions and 25
theorems occur in both. The differences are exclusively generated `_simp_*`
helpers under three field-simplification proofs. Both compiled artifacts pass
the complete native axiom audit; generated-helper counts are therefore recorded
per run rather than treated as a stable mathematical inventory.

### Reproducing the exact source-closure check

From a checkout containing this change, with the pinned Mathlib checkout and
the corresponding Lean executable already initialized:

```bash
python3 tools/quality/check_clifford_dirac.py \
  --mathlib-root /absolute/path/to/pinned/mathlib \
  --lean /absolute/path/to/pinned/lean \
  --output /absolute/path/to/fresh/output \
  --target InfoGeometry.Algebra.CliffordBivectorAction \
  --target InfoGeometry.Algebra.MajoranaSignatureObstruction \
  --target InfoGeometry.Geometry.BlochBallMetricComparison \
  --target InfoGeometry.Modular.KMSOrientationCounterexample \
  --target InfoGeometry.Epistemology.MajoranaProseArchetypes
```

The maintained checker acquires the shared lock. The acceptance runs did not use
`--skip-audit`; independent runs did not use `--incremental`. Actual run paths,
source identities, compiled artifacts, and outputs are in the receipts below.

### Standard Lake scope

The successful final Lake command was:

```text
lake --packages <exact-local-pinned-package-paths.json> --wfail build InfoGeometry
```

The child log records nine completed serial native invocations: a compiler
Git-hash probe and the eight source compilations. Every invocation exited 0.
No two recorded native invocations overlapped.

The final Lake check is scoped to an exact source export of these eight modules,
with a standard `lakefile.toml`, the same Lean toolchain, and the same Mathlib
and eight transitive package revisions. The selected native compiler runs with
one thread, a 6144 MiB memory bound, and asynchronous elaboration disabled.
The runtime overlay serializes compiler children while the maintained global
lock remains held. Local package paths locate the pinned checkouts; they do not
change the published package revisions.

The first Lake monitoring attempt failed when its process-group inspection
could not read a child process environment under `/proc`. It produced no
accepted build receipt. The retry retains the same source/pin guards and
serial compiler overlay, waits on its own Lake process handle, and drains the
compiler mutex while holding the global lock; it does not inspect process
environments or request Lake termination.

This checks Lake dependency management for the complete selected closure. It
does not invoke the repository's unrelated plugin packages or every root
default target, and it is not an exhaustive repository build.

## Evidence index

- `verification/dev/report.json`: five-owner development receipt and complete
  eight-module source map.
- `verification/dev/axioms.log`: 104-declaration transitive axiom audit.
- `verification/qa-core/report.json`: independent fresh core rebuild and audit.
- `verification/qa-core-review.md`: independent core semantics, output identity,
  and evidence-manifest review.
- `verification/qa-metric/report.json`: fresh independent metric receipt.
- `verification/qa-metric-review.md`: metric acceptance and generated-helper
  count reconciliation.
- `verification/semantic-final.json`: the five-owner static semantic-content gate.
- `verification/dependency-audit/receipt.json`: successful declaration export
  with auditor, output, and graph hashes.
- `verification/dependency-audit/compiler.log`: all direct references and five
  registry soundness reports.
- `verification/lake/report.json`: successful standard Lake receipt, exact
  package revisions, runtime identity, source guards, and child-log digest.
- `verification/lake/lake-build.log`: eight source builds and the completed
  3,163-job dependency tally.
- `verification/lake/compiler-children.jsonl`: serial native invocation log.
- `verification/lake/monitor-attempt1.json`: the earlier rejected monitoring
  attempt, retained separately from the successful build.
- `verification/semantic-review.md`: final independent review of all five
  source files, exact theorem scope, and corrected intake attribution.

The `evidence-sha256.json` files retain the relative paths of their recorded
logs and generated audit sources. Entries beginning `repository/` refer to
the unchanged maintained verification helpers in the repository.

### Publication packaging

The three generated `CliffordDiracAudit.lean` inputs are archived byte-for-byte
as `CliffordDiracAudit.lean.txt`. They are historical outputs of the maintained
source-closure checker, which regenerates and executes an audit on every normal
run. They are not additional maintained mathematical modules. The original
receipts, hashes and source-path keys remain unchanged;
`verification/archive-paths.json` maps each recorded path to its archived file.

The live declaration exporter moved without a byte change from
`docs/prose-archetypes/DependencyAudit.lean` to the canonical source module
`lean/InfoGeometry/Epistemology/MajoranaProseDependencyAudit.lean`. It imports
the five accepted owners and runs the same declaration export and five registry
audits. This source is included in the repository's existing locked Lake route.
The earlier export receipt records the original path and continues to identify
the same source bytes. The initial eight-module mathematical closure and its
acceptance counts are unchanged; the publication check additionally builds
this audit module. No gate rule, toolchain pin or dependency pin was changed.

## Limits of the certification

The checked conclusions are exactly the theorem types documented in the
README. In particular:

- The Clifford file constructs a bivector Lie subalgebra and its vector action;
  it does not identify a spin group or construct a super-Poincaré extension.
- The metric file compares explicitly defined coordinate bilinear forms and
  proves positivity on the open ball. It does not derive the Bures formula from
  matrix fidelity, establish an SLD pullback, or prove hyperbolic completeness.
  Its no-constant-rescaling witness is a one-dimensional radial restriction.
- The signature obstruction uses a positive real inner-product space and an
  everywhere-defined real linear operator. Indefinite adjoints and unbounded
  domains are different settings.
- The KMS file uses real two-by-two matrices and a certified inverse. It proves
  an algebraic orientation counterexample, not holomorphic strip continuation.
- The registry carries exact mathematical proofs. It is not an automated prose
  parser and does not infer a physical causal relation from a phase number.
- The proposed clocks, field content, mass mechanism, topological phases,
  universal constants, and gravitational dynamics remain additional model
  obligations recorded in the source-linked ledgers.

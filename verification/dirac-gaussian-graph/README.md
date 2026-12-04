# Dirac / Gaussian / normalized graph verification

## Current acceptance status

The December 4 verification **passes for the selected 13-source native Lean
closure and all declarations owned by the three modules below**. The repaired
source is commit `4d040539439ccbf5dd1e3a98e82a6dd45d2fdd39`, whose parent is
`fdffdeeb85f827f608f185fa7d31b30f45ac312a`. These are local verification results
for the existing PR496; they do not claim a successful remote CI rerun or a
whole-repository native build.

| Check | Observed result and evidence |
|---|---|
| Fresh native compilation of the selected closure | **PASS**, all 13 sources; [result](20261204/native/result.json), [log](20261204/native-check.log) |
| Full module-owned declaration and axiom audit | **PASS**, 132 declarations: 113 theorems and 19 definitions; [audit](20261204/native/declaration-audit.jsonl) |
| Audited declaration dependency DAG | **PASS**; [dependency order](20261204/native/dependency-order.json) |
| Actual installed pre-commit hook on the staged repair delta | **PASS**; [execution](20261204/staged-hook-current-delta.json), [log](20261204/staged-hook-current-delta.log) |
| Actual installed pre-commit hook on the complete base-to-head staged delta | **PASS**, five changed Lean files including `All.lean`; [replay](20261204/staged-replay.json), [log](20261204/staged-hook.log) |
| Actual pre-push gate on the published-parent-to-repair source delta | **PASS**, including the root Lake build of the three changed owners (3358 jobs), scoped axiom/debt, semantic-content and tracked-scope audits; [execution](20261204/pre-push-retry.json), [log](20261204/pre-push-retry.log) |
| Whole-repository native compilation | Not certified |

The three selected owners compile without warnings, with warnings treated as
errors. Some inherited dependencies emit warnings; this is not a claim that
the entire closure is warning-free. The accepted run is fresh and uses **no
incremental reuse**. Its command and complete source/dependency provenance are
preserved in [command.json](20261204/command.json) and
[source-manifest.json](20261204/native/source-manifest.json).

The native result and manifest record `repository_head` as `fdffdeeb...`
because compilation ran before the repair commit was created. Their source
hashes identify the repaired working-tree contents committed as `4d040539...`,
not the earlier published source. The repaired owner SHA-256 values are:

| Owner | SHA-256 |
|---|---|
| `DiracFactorizationContracts.lean` | `9c23a214ff468508642539181a6a042d85dae7f3b29ba970b1a7611109d7197e` |
| `RealGaussianSqueeze.lean` | `f3fab57810ae225f066f81de1540680831e8edb04435bf83768ab73c7ba95fd1` |
| `RealGraphNormalization.lean` | `19cac66902e7122930a8754f285a158f14800d624e1ce972c192cd628a7b2158` |

## Exact acceptance scope and pins

The audited owners, in order, are:

1. `InfoGeometry.Canonical.DiracFactorizationContracts`
2. `InfoGeometry.Geometry.RealGaussianSqueeze`
3. `InfoGeometry.OperatorAlgebra.RealGraphNormalization`

The audit selects declarations by actual module ownership, including generated
and private constants. The counts above are module-owned declaration counts,
not a count of hand-written public statements. Each owner is nonempty. Every
owned declaration passes the safe/total checks, has no local axiom, and has
no transitive axiom beyond `propext`, `Classical.choice`, and `Quot.sound`.
The declaration DAG orders formal dependencies; it does not establish a
physical causal interpretation.

- Lean: `leanprover/lean4:v4.34.1`.
- Compiler commit: `5045d0056413266e57c625dcd7c365b10e377c52`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Repository comparison baseline: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.

The verification uses one Lean thread. No dependency or toolchain revision,
axiom whitelist, or acceptance gate is changed.

## Staged-hook replay and remote verification

The current-delta hook checks the staged December 4 repairs. The separate
full-base replay checks the complete baseline-to-`4d040539...` source delta,
including `All.lean`. Both invoke the actual `.githooks/pre-commit`.

The full-base replay initially could not create a duplicate clone because of
disk exhaustion; that attempt failed before the hook ran. The successful
alternative used a disposable Git directory and index, borrowed the original
object database, and read the complete original worktree. Its temporary
`HEAD` identified the comparison base while its index represented the repaired
head tree. The index tree was identical before and after the hook. The
original repository's index and `HEAD` were untouched. This is a staged source
gate, not native compilation of all modules imported by `All.lean`.

`.github/workflows/dirac-gaussian-graph.yml` independently fetches the exact PR
head and comparison base, obtains native Mathlib artifacts at the pinned
revision, and freshly compiles the selected 13-source closure before the full
owner audit. Its disposable-clone hook replay rejects empty Lean deltas,
changed index trees, nonzero exits, and timeouts. Failure-only sequential
Gaussian and Graph compilation probes expose diagnostics without changing a
failed main result; they are not axiom audits. The local PASS above does not
replace a remote workflow result.

The first local pre-push attempt stopped during Lake package loading because
the pinned Stacks checkout was absent; its failure record is retained in
`20261204/pre-push.json`. Restoring the existing Stacks, Atlas and
HomotopyHypothesis revisions allowed the actual hook to complete successfully.
The passing hook covers `fdffdeeb...` to local repaired source `4d040539...`;
its selected root-Lake build is separate from compiling the entire repository.
No dependency revision or gate was changed. The evidence/documentation update
that follows preserves the exact checked Lean and gate source bytes.

## Historical provenance and repairs

The earlier evidence is retained as history rather than relabeled as current
acceptance:

- The first December 3 local native attempt stopped in unchanged
  `Cl3ComplexMatrixProduct` before reaching a new owner. Its checker exposed
  neither a compiler diagnostic nor the Lean child's numeric return code;
  an OOM cause was not established. A separate local commit attempt had its
  Python hook process killed. Neither attempt established acceptance.
- GitHub Actions run `47150397384`, recorded in `ci-first-run.json`, freshly
  compiled the seven unchanged Dirac dependencies and found three scalar
  rewrite failures in the Dirac owner. Its staged replay failed before hook
  invocation because the comparison-base object was absent. The subsequent
  repair supplied the distributivity rewrites and fetched both refs explicitly.
- GitHub Actions run `47160626998` checked published source `fdffdeeb...`.
  Dirac compiled, but the remaining owners failed. Gaussian needed the native
  real `StarOrderedRing` import, an unambiguous inverse-product lemma, and
  removal of unused section instances. Graph needed two local instance-style
  repairs and an explicit definitional unfolding before a matrix-vector
  rewrite. Its actual staged hook also exposed the missing concrete T16
  noncommutativity witness.
- The December 4 repair imports `Mathlib.Algebra.Order.Star.Real`, qualifies
  `_root_.mul_inv_rev`, and omits the unused Gaussian instances. Graph changes
  two `letI` declarations to `let` and exposes the beta-redex in the reverse
  graph-invariance proof. Dirac supplies an actual real two-by-two swap matrix
  and proves its noncommutation with the existing two-level Hamiltonian by
  their `(0, 1)` entries. These repairs preserve the mathematical conclusions
  and do not weaken the gates. The fresh compilation, complete owner audit,
  dependency DAG, and two staged-hook checks now pass as recorded above.

`cache-provenance/` preserves an older, independent celestial verification.
Its PASS and declaration counts belong to that task. Six unchanged dependencies
were prepared for a possible December 3 incremental continuation:
`Cl3ComplexMatrixProduct`, `FiniteSpinAlgebra`, `GullDoranPseudoscalarBridge`,
`OrientedPfaffianMatching`, `MajoranaPfaffian4`, and `RealPauliPfaffianKernel`.
Their source snapshots, source manifests, checked-source records, compiler and
package pins, and preserved run evidence were compared. The original review
hashed run records, not `.olean` files; the actual copied `.olean` hashes were
measured at reuse time and recorded in `cache-provenance/reuse.json`. No new
owner artifact was reused. **The accepted December 4 run does not rely on that
incremental continuation.** Raw logs remain unmodified, including inherited
warning whitespace; binary build artifacts are not committed here.

The earlier deterministic 12-node intake-poset enumeration and its rejection
of disabled Python assertions remain recorded in `intake-poset-result.json`
and `poset-execution.json`. They are finite computational witnesses, separate
from both the Lean declaration DAG and physical causality.

## Reproduction

From the repository root, use the exact Lean executable and a clean Mathlib
checkout with native dependency artifacts at the pinned revision. Set
`FMD_MATHLIB`, `FMD_LEAN`, and a fresh `FMD_CHECK_DIR`, then run:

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

python3 tools/quality/operator_geometry_dependency_order.py \
  "$FMD_CHECK_DIR/declaration-audit.jsonl" \
  "$FMD_CHECK_DIR/dependency-order.json"

python3 verification/dirac-gaussian-graph/check_intake_poset.py
```

Do not add `--incremental` when reproducing the accepted fresh run. The
manifest records all compiled source hashes, package pins, and checker hashes.
For the staged gate, replay the recorded full base-to-head index setup or use
the workflow's disposable-clone procedure before running
`bash .githooks/pre-commit`; a hook run on an empty staged Lean delta would not
reproduce this evidence. The intake-poset script is a Python computation,
not a Lean theorem about the physical interpretations assigned to its nodes.

## Mathematical and physical scope

`docs/RELATIVISTIC_FMD_FORMALIZATION.md` describes the finite real matrix
results: ordered noncommutative block-square defects, central-mass products
with the existing real Dirac signature, a symmetric-operator variance identity,
and concrete real two-level variance and noncommutation examples.

The graph construction supplies a CFC inverse square root, a normalized
rectangular graph embedding, its actual orthogonal projector, and a full
orthogonal completion. The ordered Riccati equation is equivalent to actual
graph invariance; block diagonalization is conditional on that equation.
A lower bound assumed on the selected graph is transported through the
normalization. The Gaussian results provide inverse squeeze maps, distinct
covariance and precision transport, positivity under congruence, and a
pointwise envelope pullback on the existing real Siegel carrier.

These results do not construct continuum or unbounded Dirac operators and
their domains, prove existence of a Riccati solution, select a positive-energy
spectral graph, or establish interacting no-pair stability. They do not prove
Gaussian closure under physical Lorentz boosts or nonlinear UCOM maps,
normalized general transformed Gaussian integrals, or many-body nuclear
predictions. Combined PR495/496 acceptance and a whole-repository build are
outside this verification record.

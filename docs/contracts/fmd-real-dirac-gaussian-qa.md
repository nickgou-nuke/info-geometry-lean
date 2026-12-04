# Independent publication QA — 2026-12-04

Role: QA-A. This reviewer authored no theorem-bearing source and performed no
remote publication. The semantic A-A review was produced by a separate agent.

## Disposition

**The candidate remains `[qa_blocked]` for native mathematical acceptance.**
The completed source/metadata review supports publication as the explicitly
authorized, unaccepted draft. It does not support a kernel-verified,
axiom-audited, release-ready, or whole-repository build claim.
The final source-gate disposition is **FAIL with one recorded carrier-parser
limitation**. Publication must not be described as a successful pre-commit or
pre-push validation.

At review time the independent checkout was `/tmp/fmd-publication-20261204`,
at base commit `e2aa23c786c63c8992e8936346ed5f7782e4e164`, with exactly 14
task-owned staged paths. `core.hooksPath` was `.githooks`.

## Exact source identity

| Owner | SHA256 |
|---|---|
| `InfoGeometry.Physics.FMDDiracFactorization` | `18dc667257a5edc56691377a8549901f6b28466a824ac6c89e514c14c5490df4` |
| `InfoGeometry.Physics.FMDVariationalEnergy` | `7a0bfceaaa8f6c869de40ae431851898d32c123dd8d4b1d16aeac90440a594a6` |
| `InfoGeometry.Physics.FMDGaussianWidth` | `11af8c5d6c3423e0a4cdf94a00c4a8f24bb2732ba576374faf71b546f610cdf4` |
| `InfoGeometry.Physics.FMDExamples` | `e2abd868a9a2a2f5018e0742173305edb9862e18c2a80cac3233a230b572abe7` |

These are the final publication hashes and match the status JSON. Energy and
Gaussian width remain byte-identical to their recovered candidates. The Dirac
file adds only a direct import of its already-used noncommutativity witness;
the examples file joins one existing scalar helper type onto one line. The
recovered copies remain unchanged, and the original hashes are separately
preserved in the status record. Both minimal repairs received separate A-A
review. The intake
hash is `d2d61e3e28d549df4f4551b768e5cd9997021359d798cb520d67f483c86cb0c5`,
matching the original attachment record. The A-A report hash is
`255c4decce9d871fcdf219e6d8c544b696fc948b45a4b77504a347d90719ff25`, reported
by the orchestrator after adding A-A's final reversion closure and removing
only trailing whitespace in a displayed diff. The earlier published repair
report, independently hashed during QA, was
`e45634000e9ae7aa125372d45af0b26134904e0b687a31cb8d791b633e62d280`.
The source hashes above were independently checked after reversion. These
hashes establish artifact identity only.

The complete 14-path staged/worktree fingerprint is recorded in
`/tmp/fmd-publication-final-source-analysis.json`. Every examined staged blob matched
its working-tree bytes. That snapshot preceded the final A-A closure and QA
status insertion. The parent subsequently adds those review records and
replaces pending status fields with the actual outcomes below; those
administrative updates are not changes to the theorem owners or their
semantic acceptance.

## Completed source and metadata checks

- `git diff --cached --check` exited 0.
- JSON documents parsed successfully. Every declared acceptance theorem name
  exists textually in its corresponding owner; this is source inventory, not
  elaborated declaration evidence.
- Every direct owner import is listed in the intent envelope. QA identified
  the initial omission of `Mathlib.Analysis.Real.Sqrt` and `Mathlib.Tactic`;
  both were added and staged, then independently rechecked.
- The dedicated audit imports and enumerates exactly the four owners in the
  required order: Dirac, energy, Gaussian width, examples. Its source includes
  generated declarations through environment ownership; rejects unsafe,
  partial, and local-axiom declarations; and transitively permits only
  `propext`, `Classical.choice`, and `Quot.sound`.
- The maintained checker changes only the missing `check_output` completion
  and the selected-owner comparison (`OWNERS` to `owners`). No verification
  requirement is removed by that two-line repair.
- The intent, status and contract retain all material boundaries: bounded real
  operators; actual real matrices and Gaussian measure; explicit commutators;
  stipulated covariance family; existing Fisher trace-form evaluation; no
  claim of a Lorentz pushforward, BKM identification, gravity bridge, or
  arbitrary-family minimizer theorem.
- The source and workflow Python blocks passed `ast.parse`; this parses code
  without executing the regression tests, graph calculation or native tools.
- The 246-line workflow parsed as YAML. All seven `run` blocks passed
  `bash -n`; all four embedded Python blocks parsed. Its sole permission is
  `contents: read`, and its explicit event keys are `pull_request` and
  `workflow_dispatch`.
- The workflow retains exact PR head/base, Lean 4.34.1 and the Mathlib pin,
  checksum verification of the Lean archive, single-thread native execution,
  the maintained shared lock, all 24 repository modules and the exact four
  audit owners, warnings-as-errors, failure-preserved evidence, and
  post-audit dependency extraction. These are source observations, not an
  assertion that a hosted run succeeded.

The source-analysis output is `/tmp/fmd-publication-source-analysis.json`.

## Heuristic vacuity scan

The tracked `tools/scripts/vacuity-linter.py` symlink resolves to
`scripts/vacuity-linter.py` in this checkout. The command run for each of the
four owner paths was:

```bash
python3 tools/scripts/vacuity-linter.py <owner-path> --json
```

All four commands exited 0. Dirac and examples had no reported patterns.
Energy and Gaussian width each had the heuristic's generic `auto_prover`
finding for `nlinarith`. The inspected uses derive a norm-zero consequence
from a squared norm and a scalar consequence of two actual matrix-entry
equalities. They do not prove `True` or replace the target by an assumption.
This tool is a regular-expression heuristic despite its header's AST wording;
its numerical scores are not kernel evidence or a mathematical proof of
non-vacuity. Complete output is
`/tmp/fmd-publication-vacuity-heuristics.json` and the subsequent
`/tmp/fmd-publication-vacuity-heuristics-final.json`. The latter binds each
row to its scanned source hash: energy, Gaussian width and examples match the
final publication bytes, but its Dirac row belongs to the rejected temporary
`Matrix.mul` candidate and must not be represented as a scan of the final
Dirac hash. The initial Dirac scan covered the recovered source; the final
Dirac source differs from it only by the independently reviewed direct import.

## Serialized regression and graph attempt

The reviewer attempted exactly one nonblocking acquisition using the maintained
`tools.build_lock.acquire_build_lock(None,
"fmd-publication-independent-static-qa", block=False)`.

It returned `BuildLockBusyError`: `/tmp/info-geometry-build.lock` was held by
`operator-geometry:2`, PID 2. Accordingly **no regression test or graph
calculation was executed by QA**. The intended commands were:

```bash
python3 -m unittest discover -s tests -p test_operator_geometry_audit_scope.py -v
python3 scripts/check_fmd_intake_poset.py
```

The existing suite contains 10 test cases, but no current PASS count is claimed.
The graph script was read and parsed; its prospective JSON output is not treated
as an observed computation. The blocked result, including lock metadata, is
recorded in `/tmp/fmd-publication-locked-qa.json`. No process was killed and no
alternate lock was substituted.

## Staged source gate

The read-only staged source analysis was invoked as:

```bash
python3 tools/quality/proof_proxy_staged_gate.py \
  lean/InfoGeometry/Physics/FMDDiracFactorization.lean \
  lean/InfoGeometry/Physics/FMDVariationalEnergy.lean \
  lean/InfoGeometry/Physics/FMDGaussianWidth.lean \
  lean/InfoGeometry/Physics/FMDExamples.lean \
  lean/InfoGeometry/All.lean \
  tools/quality/FMDDeclarationAudit.lean
```

Initial result: **FAIL, exit 1**. Its log is
`/tmp/fmd-publication-staged-gate.log`. Fourteen unchanged imports of the
`All` umbrella were present in the Git index but absent from the sparse working
tree. The gate also required the already-used matrix noncommutativity witness
to be a direct import of the Dirac owner, and did not recognize the multiline
scalar `have hform` header in the examples' quadratic lower-bound proof.

The orchestrator materialized the unchanged baseline `proofs` directory,
added the direct witness import, and joined the existing scalar helper header
onto one line. QA independently checked the resulting source identities and
read the A-A repair addendum. No gate or acceptance policy was changed. The
theorem statements and mathematical proof obligations are unchanged by these
corrections.

Second six-path gate: **FAIL, exit 1**, with exactly one remaining finding in
the Dirac owner. The `All` sparse-source mismatch and examples scalar-helper
findings were resolved. Output is
`/tmp/fmd-publication-staged-gate-final.log`.

Read-only diagnostics established that the screener obtained an empty matrix
carrier set for the Dirac owner's aliases/power notation while detecting its
endomorphism products. In that case its imported-witness loop considers no
carrier, so even the direct imported real/generic matrix witness is not
accepted. Ascribing the existing matrix product's left operand alone did not
resolve this source-parser limitation. Spelling that same existing product as
`Matrix.mul (matrixUnit10 : Matrix (Fin 2) (Fin 2) ℝ) matrixUnit10` did expose
the actual real two-by-two carrier; the existing direct witness then matched.
This diagnostic used an in-memory candidate and changed no repository file.
The parent temporarily adopted that product spelling in the existing
obstruction theorem. A-A's pinned-source inspection then found that
`Matrix.mul` was not exported as the proposed native term constant. QA's
recommendation was premature without that source check.

Third six-path gate: **exit 0, `proof_proxy_staged_gate: ok`**, on the rejected
Dirac hash
`fa3405a6826b9fb1dd2ac22772e191218a5e468036587e77570574037cc9eb3f`.
Output is `/tmp/fmd-publication-staged-gate-resolved.log`. This PASS was
explicitly discarded: source-screener recognition cannot authorize an absent
native API. It does not apply to the published source or imply Lean acceptance.

The parent reverted the proposal to the exact previously audited native-infix
Dirac hash `18dc667257a5edc56691377a8549901f6b28466a824ac6c89e514c14c5490df4`.
QA independently checked that current hash after the reversion. The other five
Lean paths are unchanged from the second gate attempt. Therefore the applicable
final result remains the second attempt's **FAIL with one T16 finding**, not
the discarded third PASS. No further source-gate attempt was run. The gate was
never weakened or bypassed with a dummy witness or invented alias.

The normal local commit/pre-commit hook and pre-push gate were not run.
The authorized publication route is a GitHub API draft with the failed source
gate, blocked tests and pending native validation all recorded explicitly.

## Native acceptance and integration still outstanding

QA did not invoke Lean, Lake, native declaration collection or the dependency
order extractor. `lean --version` and `lake --version` were not executed here.
The source pin is `leanprover/lean4:v4.34.1`, and the manifest pin is
`d13f23b723b8a846827a245b89c10fc7d3f11612`. No elaborated declaration count,
native warning count or actual transitive axiom footprint is available from
this QA run.

The dedicated workflow targets the 24-module closure, not the much larger
`InfoGeometry.All` umbrella. Normal root/pre-push validation also still needs
explicit routing for `tools/quality/FMDDeclarationAudit.lean`. A future passing
selected-closure run must not be relabeled as umbrella or whole-repository
acceptance. Keep the published PR draft until exact-source native checks and
independent QA provide the required evidence.

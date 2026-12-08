# Lean federation validation record

Audit date: 2026-12-08.

## Source and scope

- Repository: `https://github.com/nickgou-nuke/info-geometry-lean`.
- Published source base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Local implementation branch: `codex/lean-federation-20261208`.
- Runtime: Python 3.12.16; the tooling requires Python 3.11 or later.
- Change surface: three Python tools, the dated immutable catalog, documentation,
  and two test modules. No Lean owner, root Lake configuration, toolchain pin,
  existing extractor, or database-ingestion owner was changed.

This is an operational validation of the federation layer. It is not a Lean
build receipt, a theorem acceptance record, or evidence that a database or
external agent client is connected.

## Independent source review

The source reviewer was a different agent instance from both artifact authors.
It inspected the complete implementation and tests, including their reused
owners. Findings were resolved before the final test run:

- Reject capture-child symlinks before digesting their targets.
- Require the supported metadata/row schema and consistent module identity.
- Label import closure as bounded lexical recognition, with parser exclusions.
- Return MCP tool errors for malformed graph input while keeping the server alive.
- Reject invalid JSON-RPC ids without echoing them into response identifiers.

The reviewer closed the revised source review. It subsequently approved the
test adjustment accepting either a JSON parsing rejection or a JSON-RPC envelope
rejection for a deeply nested array, while retaining the server-recovery assertion. The reviewer
did not execute the tests.

## Author validation

The decisive suite was run through the repository's existing exclusive build
lock after source-review closure:

```bash
python3 -m unittest discover -s tests/lean_federation -v
```

Result: **32 tests passed**, exit status **0**, reported duration **0.506 s**.
The full local run log is
`artifacts/lean_federation/validation_author.log` (generated, not committed).

Coverage includes immutable pins, root/transitive collisions, local-path and
dirty-source uncertainty, non-overwriting workspace planning, committed lexical
imports, forbidden build layouts, MCP negotiation/validation/error recovery,
existing declaration-graph retrieval, and trace integrity/provenance/loss states.
Trace tests use synthetic capture fixtures. No test invokes a Lean compiler.

For a reproducible serialized rerun from the repository root:

```bash
python3 - <<'PY'
import subprocess
import sys
from tools.build_lock import acquire_build_lock

lock = acquire_build_lock(None, "lean-federation-validation", block=True)
try:
    result = subprocess.run(
        [sys.executable, "-m", "unittest", "discover", "-s",
         "tests/lean_federation", "-v"],
        pass_fds=(lock.fileno(),),
    )
finally:
    lock.release()
raise SystemExit(result.returncode)
PY
```

## Independent operational QA

QA was performed by an agent instance distinct from both authors and the source
reviewer. It acquired the same exclusive build lock after another task finished,
inspected compiler processes, and independently executed the following checks.

| Check | Exit | Observed result |
|---|---:|---|
| `python3 -m unittest discover -s tests/lean_federation -v` | 0 | 32 tests passed in 0.378 s |
| `python3 tools/infra/lean_federation.py profile stable-4.36` | 0 | PaperLib / stable TauCeti / Physlib: `candidate`, `build_verified=false` |
| `python3 tools/infra/lean_federation.py compare infogeometry paperlib` | 2 | Expected conflict; 10 reported conflicts and 5 unresolved local path packages |
| `python3 tools/infra/lean_federation.py compare cslib-current frontier-current` | 2 | Expected CSLib root/transitive commit mismatch |
| `python3 tools/infra/lean_federation.py module InfoGeometry.Core.IdempotencyDefect` | 0 | 85 lines, 3 external Mathlib imports; no build claim |
| `python3 tools/infra/lean_federation.py snapshot` | 0 | New inventory schema; active `lakefile.lean`; 8 task-owned dirty files at this precommit point |
| `python3 tools/infra/lean_federation.py plan --profile stable-4.36 --workspace <temporary-absent-path>` | 0 | 3 planned checkouts; destination remained absent |
| MCP subprocess with explicit repo and temporary trace-root arguments | 0 | 6 tools; malformed JSON recovery, pin comparison, unknown `bootstrap` rejection, out-of-root trace rejection, final ping |

The two exit-2 results are successful checks of expected conflict detection.
The MCP check exchanged actual JSON-RPC messages over subprocess stdio. It did
not use an external agent client.

QA's full argv, outputs, before/after hashes and status are recorded locally in
`artifacts/lean_federation/validation_qa_a.json` and
`artifacts/lean_federation/validation_qa_a.log` (generated, not committed).
The coordinator inspected both receipts. All seven reviewed source hashes
matched before and after the QA run:

```text
2535c21c4ad3650305d546ea6a3521b969027840cfd004096faff6d80553f8d4  tools/infra/lean_federation.py
fb19d658db9735d69e22645d2c2d7057209eae770055280bf07639692b02c25c  tools/infra/lean_federation_mcp.py
4e2d0769fd77430c7f220eae2e2c4332398f408d997ed9468d85bf54223f9b42  tools/infra/lean_trace_admission.py
1584c46d0902b86c30f03f006cc6af36d3bc61e2241292ad2bf32c995ad395e0  integrations/lean_federation/catalog.json
988d5616b52a5ba85fe04f9a1a9aee04af23237b0d3ecdb4a546897609fce13f  integrations/lean_federation/README.md
372841d3ac563c47c90fc6c0cfb8e791af1ea789c474bebdb3d11c553427a3c4  tests/lean_federation/test_federation.py
7d547655b1382b1ec017d9e19cf73ef4f27663e7a76c07855f836ef7f04a78b5  tests/lean_federation/test_lean_trace_admission.py
```

The validation record itself was finalized after QA. This documentation update
does not alter those executable/test/catalog/guide bytes. Source review (A-A) and
independent operational QA (QA-A) are closed for the stated scope.

## Unexecuted scope and remaining limits

- No fresh Lean 4.34.1 or 4.36.0 build, proof port, axiom audit, or full-repository
  validation was performed. No mathematical statement changed.
- The catalog's matching identities establish a migration candidate. A joint
  build and downstream checks remain necessary before declaring compatibility.
- Network bootstrap, cache download, submodule initialization, and package
  installation were not executed. Bootstrap behavior was tested without network
  side effects, including rejection of preexisting destinations.
- No live ArangoDB query/write, embedding index, ingestion generation, or database
  deployment was exercised. Graph tests use local exported-DAG fixtures.
- No Antigravity/OpenGauss client was installed or connected. Stdio protocol tests
  establish this server's behavior; client interoperability remains unverified.
- Trace admission checks recorded context consistency. It does not reconstruct
  Lean's environment, re-resolve the live `.olean` closure, replay tactics, or
  attest capture authenticity. Every result retains `proof_authority: none`.
- Module import inventories are bounded and lexical. They inspect committed
  source and are not the Lean parser or exact declaration dependency graph.
- No remote branch, issue, review comment, roadmap change, or pull request was
  published.

Operational logs are generated evidence and stay outside the source commit. The
maintained implementation, tests, catalog, and this scoped record are the
reviewable deliverable.

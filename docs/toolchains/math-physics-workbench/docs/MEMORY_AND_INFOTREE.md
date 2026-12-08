# Shared memory and Lean InfoTree integration

## Reuse the repository’s existing layers

InfoGeometry already provides declaration indexing, source-bound theorem contracts,
compiler sessions, raw InfoTree capture, validation and Arango ingestion. This
starter supplies revision-aware source packets; it does not install a database,
start agents, run Lean or claim that an existing service is available.

Keep the four existing lanes distinct even when one server hosts several databases:

| Lane | Existing source defaults | Purpose |
|---|---|---|
| Declaration/InfoTree graph | `ARANGO_*`, `infogeometry`, port 8530 | Compiled declarations, dependencies and elaboration records |
| Hive queue | `HIVE_ARANGO_*`, `hive_live`, port 8540 | Tasks, leases, worker events, candidate/review/build packets |
| Agent memory | `AICLAW_ARANGO_*`, `aiclaw_auto_rag`, port 8540 | Conversation context, decisions and rejected routes |
| Literature | `ALEXANDRIA_ARANGO_*`, `alexandria` | Papers, passages, citations and informal claims |

These are source defaults, not observations of running services. Use maintained
configuration and explicit lane settings. Do not copy credentials into packets.

The common graph should connect typed `RepositoryRevision`, `SourceFile`,
`Declaration`, `PaperPassage`, `Claim`, `Task`, `Candidate`, `BuildReceipt` and
`Review` records. Useful edge types are `imports`, `usesDeclaration`,
`formalizesClaim`, `cites`, `proposesFor`, `checkedBy`, `reviewedBy` and
`supersedes`. Each edge carries provenance and an evidence class. A lexical
`imports` edge from this starter is weaker evidence than a compiler-derived
declaration dependency. Retrieval similarity proposes a connection; it does not
prove mathematical equivalence.

Reuse `tools/infra/graphrag/hybrid_memory_schema.json` for exact hashes, structural
edges and optional text/vector overlays. Hashes are identities, not embeddings.

## Portable candidate envelope

An agent-neutral handoff can wrap a generated contribution packet as follows:

```json
{
  "schema": "math_physics.candidate_envelope.v1",
  "authority": "proposal",
  "packet_sha256": "REPLACE_WITH_GENERATED_PACKET_DIGEST",
  "source_revision": "e2aa23c786c63c8992e8936346ed5f7782e4e164",
  "target_module": "InfoGeometry.OperatorAlgebra.PeirceSpine.Basic",
  "target_environment": "REPLACE_WITH_RESOLVED_TARGET_FINGERPRINT",
  "semantic_contract": "docs/PILOT_CONTRACT.md",
  "compiler_checked": false,
  "axioms_checked": false,
  "review_state": "pending"
}
```

This example is a proposed interchange envelope, not an accepted native Hive
packet or a proof certificate. Translate it through the existing
`opengauss_ground_truth_contract.py` and Hive packet validators before enqueueing.
Keep producer, reviewer and promotion evidence separate.

## Capture and validate elaboration evidence

Run the following from an independent InfoGeometry checkout at the recorded
revision, after its selected owner build succeeds. These are existing interfaces,
not commands executed by this starter. Replace paths with actual values.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
python3 tools/infra/batch_raw_infotree_export.py lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean --lake /absolute/path/to/lake --output-dir /absolute/path/to/new-capture
python3 tools/infra/validate_raw_infotree_export.py --input-dir /absolute/path/to/per-file-capture
python3 tools/infra/arango_raw_infotree_ingest.py --input-dir /absolute/path/to/per-file-capture --build-fingerprint EXACT_COMPILER_CONTEXT_FINGERPRINT --context-layout shared --dry-run --json-out /absolute/path/to/new-ingest-plan.json
```

Select the successful per-file directory from `batch_report.json`. The batch
wrapper records source, exporter and capture SHA-256 digests plus the exact Lean
context fingerprint. That compiler context includes toolchain/manifest hashes,
Lean/Lake versions and imported `.olean` digests. The starter’s
`snapshot_fingerprint` is only a committed-source identity and must not be used
as a substitute for this compiler-context receipt. After a validated actual
ingest, `verify_raw_infotree_arango_descent.py --generation-id ID` checks the
stored generation. Dry-run ingestion creates a report, not a stored generation.

The exporter currently emits `fully_lossless=false`, `loss_audited=true`; retain
its leakage rows. `--require-lossless` deliberately rejects such captures. Raw
export success and structural validation do not certify absence of Lean error
messages: inspect `raw_infotree_messages.jsonl` and retain independent build and
axiom evidence. `.olean`, `.ilean` and InfoTree sidecars serve different roles;
join their provenance rather than treating them as interchangeable.

The native wrappers own `/tmp/info-geometry-build.lock`; do not acquire that same
lock around them. Close compiler sessions before a batch build. Use a discovered
Lake executable because the batch tool’s default is workstation-specific.

Source baseline: [existing exporter](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/DAG/RawInfoTreeExport.lean),
[batch wrapper](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/tools/infra/batch_raw_infotree_export.py),
[canonical pipeline](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/docs/CANONICAL_AGENT_PIPELINE.md).

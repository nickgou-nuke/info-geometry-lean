# Local Lean federation for mathematics and physics

Source audit: 2026-12-08. InfoGeometry base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.

The practical design is a common editor and agent interface over **several pinned
Lake checkouts**, with shared, versioned retrieval memory. A repository remains a
unit of mathematical ownership and contribution. A Lake workspace remains a unit
of dependency resolution and compilation. Neither boundary needs to coincide
with the agent workspace.

## Implemented in this change

- An offline inventory/compatibility CLI, with immutable observed profiles and
  explicit root-versus-transitive dependency conflict detection.
- A bounded, comment/string-aware inventory of committed `lean/` module imports,
  dependency-first ordering and TauCeti new-file size triage.
- A non-overwriting independent-checkout plan and explicit bootstrap operation.
- An InfoTree admission audit that reuses the existing topology validator,
  source-context fingerprints and capture digests. It distinguishes broken
  elaboration from broken data and separates memory from proof authority.
- A local, read-only stdio MCP adapter for these tools and the **existing**
  declaration-DAG search/neighborhood functions.

This change does not install Lean releases, migrate mathematical owners, change
the root Lake configuration, run a whole Lean build, deploy ArangoDB, create a
second task queue, publish PRs, or claim that optional agent services are running.
Live Arango writes, agent scheduling and proof promotion remain with their current
owners. See `VALIDATION.md` for the checks actually completed.

## 1. Pin facts before resolving a common environment

The complete observed package lists, source blob identities and immutable source
URLs are in `catalog.json`. These are retrieved source facts, not build receipts.

| Snapshot | Lean | Revision |
|---|---|---|
| InfoGeometry published baseline | 4.34.1 | `e2aa23c786c63c8992e8936346ed5f7782e4e164` |
| PaperLib stable | 4.36.0 | `e40841e338ca701766205118b02a9f4339ceef94` |
| TauCeti stable release | 4.36.0 | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| Physlib observed master | 4.36.0 | `a710980296f52359659be8abd30a2b1b3b254713` |
| TauCeti observed main | 4.37.0-rc1 | `f98bd9c3c208db35fc8f57a4d28b8c152fb83008` |
| CSLib observed main | 4.37.0-rc2 | `dbd650f23646d1be49110c87a54e1f882eefb1c7` |
| CSLib Frontier observed main | 4.37.0-rc2 | `44d4173bff3a4e8eb532cd6cde0a1b7fbebaeb73` |
| Requested Vilin97 Lean Pool fork | 4.35.0-rc3 | `01db1d7049cf9668bda1e9e106875ee1278b43e6` |

PaperLib, stable TauCeti and Physlib share Mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and the same eight Mathlib support-package
pins. PaperLib also resolves CSLib to
`22b39634cb3dc80d829683ad1f65c5680b722309` and Frontier to
`3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c`. This is a credible 4.36.0 migration
cohort. It still needs a joint build before imports are called compatible.

The observed current Frontier depends on a CSLib commit different from the
observed current CSLib root. Comparing only the two dependency lists would miss
that conflict; `compare` includes the root package in each graph.

The requested Lean Pool URL is a fork. The canonical `LeanPool/lean-pool` has
moved to 4.36.0, but its inspected Lake configuration names a different TauCeti
commit from PaperLib. Keep it separate until its exact graph is reconciled.

InfoGeometry's manifest also has five path packages: Stacks,
HomotopyHypothesis, Atlas, GIFT and InfoGeometryCore. Their directory names are
not immutable identities. They need independently recorded source commits or
content hashes before a portable full build is reproducible. Both
`lakefile.lean` and `lakefile.toml` exist; the default active configuration is
`lakefile.lean`. Do not assume changing TOML updates the package in use.

The `*-current` ids in this catalog are dated snapshots, not branches that update
automatically. Re-observe the upstream contribution base before starting a PR.

## 2. Run the local tools

Use Python 3.11 or later from the repository root. No new Python package is
needed. These commands do not execute Lean or contact external services:

```bash
python3 tools/infra/lean_federation.py snapshot
python3 tools/infra/lean_federation.py profile stable-4.36
python3 tools/infra/lean_federation.py compare infogeometry paperlib
python3 tools/infra/lean_federation.py compare cslib-current frontier-current
python3 tools/infra/lean_federation.py module InfoGeometry.Core.IdempotencyDefect
python3 tools/infra/lean_federation.py plan --profile stable-4.36 --workspace /absolute/path/lean-physics
```

`snapshot` hashes current config bytes and the changed/untracked source surface,
including staged edits. It records unresolved path packages and repository build
policy findings. It deliberately uses a new `lean_federation_inventory.v1`
schema: it is **not** the stronger `lean_source_context.v1` receipt that hashes
actual imported `.olean` files.

`module` reads **committed** `lean/` sources from Git, including a sparse
checkout's locally available objects. It masks nested comments and strings
through the existing OpenGauss screener. Its import scan is lexical, bounded and
not an implementation of Lean's parser or exact declaration dependency graph.
External imports, limits and cycles are explicit. Dirty source edits are outside
this committed inventory. Git reads disable lazy fetching; unavailable objects
produce an error instead of an implicit download.

The plan is JSON containing argv arrays and a multi-folder editor workspace
object. To actually create its **new** independent clones:

```bash
python3 tools/infra/lean_federation.py bootstrap --profile stable-4.36 --workspace /absolute/path/lean-physics --execute
```

Without `--execute`, bootstrap only prints the plan. It refuses to overwrite an
existing target, checks the resulting HEAD, and leaves partial clones visible on
failure. It does not initialize submodules, download Lean caches, run Lake or
silently reconcile mismatched dependencies. Those remain explicit later steps.

Independent clones follow this repository's build policy. Linked worktrees and
symlinked `.lake` roots are rejected by its existing build gates. Content-addressed
download caches may be shared when their keys match; mutable build directories
and incompatible Lean `.olean` artifacts may not be treated as interchangeable.

Exit statuses: ordinary inventory/candidate reports return 0; an explicit pin
conflict, invalid input, rejected trace or partial bootstrap failure returns 2;
an unbound trace needing quarantine returns 3. A zero inventory exit is never a
Lean success certificate. `unresolved` dependency reports also carry explicit
unresolved fields and do not authorize a build/cache promotion.

## 3. Shared agent interface

Launch the adapter as a local stdio process:

```bash
python3 tools/infra/lean_federation_mcp.py --repo /absolute/path/info-geometry-lean --index-dir /absolute/path/dag/index --trace-root /absolute/path/infotree-captures
```

Six tools are exposed:

| Tool | Actual evidence |
|---|---|
| `workspace_inventory` | Version/config and dirty-source metadata |
| `compare_pins` | Necessary equality/conflict checks on observed package identities |
| `module_inventory` | Bounded committed lexical import inventory |
| `audit_trace` | Capture integrity, topology, errors, losses and provenance |
| `search_declarations` | Existing `arango_causal_memory.local_search` over exported DAG files |
| `query_declaration_graph` | Existing `local_neighborhood` over declaration/constant edges |

There is no arbitrary command, arbitrary AQL, build, worker-start, proof-promotion
or remote-write tool. Trace paths stay under the configured root. Missing DAG
files produce an error; the adapter never silently refreshes them. Existing local
DAG parsing is a retrieval projection and does not attest freshness or full row
integrity. Return values retain `retrieval_only` / `proof_authority: none`.

An Antigravity workspace can use this entry under `.agents/mcp_config.json`.
Replace the example paths with actual checkout/index paths; merge this entry
into existing configuration instead of replacing that configuration:

```json
{
  "mcpServers": {
    "infogeometry-federation": {
      "command": "python3",
      "args": [
        "/absolute/path/info-geometry-lean/tools/infra/lean_federation_mcp.py",
        "--repo", "/absolute/path/info-geometry-lean",
        "--index-dir", "/absolute/path/dag/index",
        "--trace-root", "/absolute/path/infotree-captures"
      ],
      "cwd": "/absolute/path/info-geometry-lean"
    }
  }
}
```

The same stdio contract can be registered in other MCP clients using their
configuration syntax. No external Antigravity/OpenGauss client was installed or
connected as part of this source change. The external Math Inc OpenGauss source
could not be fetched during research; its version/CLI remains unresolved. The
repository-owned `opengauss_cli.py` and TeamAntigravity/Codex protocol are
separate, existing implementations and can continue to supply local workflows.

Choose one scheduler per task. The existing Hive queue already provides claims,
leases, heartbeats, completion and build/audit/promotion roles. Session subagents,
Antigravity teamwork and TauCetiWorker must not independently own the same job.
All Lean builds still pass through the shared repository lock.

## 4. Reuse the InfoTree and Arango pipeline

The inspected pipeline already exists:

1. `lean/DAG/RawInfoTreeExport.lean` captures the compiler's information forest.
2. `tools/infra/batch_raw_infotree_export.py` serializes capture, binds source and
   exporter hashes, fingerprints imported artifacts and validates per-file data.
3. `tools/infra/validate_raw_infotree_export.py` checks topology and references.
4. `tools/infra/arango_raw_infotree_ingest.py` supports immutable generations.
5. `tools/infra/arango_raw_infotree_graph.py` binds the graph to completed receipts.

Use the maintained batch driver's portable `--lake lake` override, and inspect
its required target artifacts before capture. The default executable path in
that driver is workstation-specific. Audit **per-file** captures:

```bash
python3 tools/infra/lean_federation.py trace /absolute/path/per-file-capture --repo /absolute/path/info-geometry-lean
```

Admission first parses every required JSONL row strictly, then calls the existing
validator. It checks row counts, source-provenance digests, context fingerprint
self-consistency and source/exporter/lockfile bytes when a repository is supplied.
It also detects ordinary file changes across its multi-file read.

| Observation | Admission result |
|---|---|
| Valid topology, source-bound bytes, recorded elaboration errors | Negative memory |
| Valid topology, source-bound bytes, no recorded errors | Navigation memory |
| Missing per-file receipt / unbound merged capture | Quarantine |
| Malformed rows, changed source, digest mismatch, contradictory losses | Rejected |
| Any of the above | No proof authority; no replay certificate |

The raw exporter deliberately emits `fully_lossless=false`, `loss_audited=true`.
It records omissions involving compiler environments, expression/syntax
representations, assignments and dynamic values. It can write a valid capture
and return zero even when command elaboration emitted error messages. Neither
export success nor the topology validator alone can certify a Lean module.

The stronger context receipt is constructed by
`pantograph_environment.build_lean_context_manifest`; it includes actual
imported/target `.olean` hashes. This new audit verifies its **recorded** digest,
but does not re-resolve the live import closure or replay tactics. It explicitly
leaves those states unchecked. Hashes establish consistency, not authenticity.

For Arango, retain the existing declaration DAG, raw InfoTree, Hive queue,
aiClaw episodic memory and Alexandria literature lanes. A common MCP interface
can coordinate them without collapsing their schema or proof authority. Existing
generation ingestion uses `--build-fingerprint` and `--context-layout shared`.
Do not pass `--require-lossless` to a current projected capture while expecting it
to pass. The current change does not start or validate an Arango server.

An additional federation binding should carry repository identity, commit,
dirty-source digest, toolchain, resolved manifest digest, source-file digest,
extractor version, capture/context fingerprint, authority and acceptance state.
These are a proposed envelope around existing records, not a new deployed schema.
Goal hashes are retrieval keys; they must include local context, universe and
instance environment information when used for exact-match decisions. Structural
WL/de Bruijn hashes are not semantic vectors or equivalence proofs. Failed tactic
searches are observations under their recorded environment and budget, not
mathematical impossibility certificates.

## 5. Migration and contribution sequence

Start with a source-backed component and minimize its dependency closure:

| Candidate owner | Inspected scope | First action |
|---|---|---|
| `Core/IdempotencyDefect.lean` | 85 lines, arbitrary associative rings, three Mathlib imports | Pilot 4.36 import/proof migration; search existing Mathlib/TauCeti API first |
| `Core/PeirceDecomposition.lean` | Four corners and multiplication routing | Separate generic ring lemmas from broader finite-spin imports |
| `Singular/MoorePenrose.lean` | Star-ring relation/uniqueness plus analytic sections | Separate algebraic uniqueness from operator existence/construction |
| `Singular/Drazin.lean` | Drazin equations, index/projector and transport laws | Reconcile existing canonical/singular definitions before export |

These files are under `lean/InfoGeometry/`. Source review is not a new build.
For example `defect (x+y)-defect x-defect y = x*y+y*x` retains noncommutative
order. Peirce's four-term expansion is distributive without idempotence; corner
routing needs the projector hypothesis. An API port must preserve those scopes.

TauCeti already has relevant roadmap targets. Moore-Penrose targets PD-C19 through
PD-C27 appear in OperatorTheory/PolarDecomposition; modular/KMS material appears
under VonNeumannAlgebras and OperatorAlgebraDynamics. Roadmap presence is not
evidence that a theorem remains unimplemented. Inspect current declarations,
hypotheses and consumers before selecting a contribution.

For each selected component: search overlap; write its exact contract; port its
minimal closure into the target's own native carriers; run target build and axiom
audit; independently review semantics; then prepare an upstream-sized patch.
Rebuild downstream consumers before replacing local owners with upstream imports.

Current TauCeti rules require new files of at most 1,000 lines (existing-file
ceiling 1,500), a leading module-system opt-in, no nonstandard axioms, an exact
roadmap fit for new mathematics, and the PR template's quality pass. The earlier
1,250-line claim was incorrect. A general information-geometry migration is not
blanket authorization for new roadmap scope. Human curation applies to roadmap
changes; no roadmap issue or PR is automatically created by this toolchain.

Physlib has separate Physlib, PhyslibAlpha and QuantumInfo routes. General
algebra should use the most appropriate mathematical upstream; physics modules
need a precise physical statement and the destination's conventions. Novel
interpretations stay explicitly local while their mathematical implications are
developed. CSLib/Frontier are optional foundations for relevant computational
constructions, not mandatory dependencies of every operator theorem.

## 6. Keep paper formalization productive

Use an independent Lake package per paper, with paper provenance and statement
mapping. PaperLib supplies reusable mathematics; current paper repositories are
organized separately by period. Reuse its blueprint/metadata idea and explicit
tracking of background dependencies.

PaperLib's private `megatheorem` declarations are real axioms, tracked by its
audit; they do not prove the missing result. InfoGeometry and TauCeti acceptance
allow only `propext`, `Classical.choice`, and `Quot.sound`. Keep externally
axiom-dependent work in a separate conditional reference lane. In local promoted
owners, express missing background as explicit hypotheses or task contracts,
then prove/discharge it. Never conceal it in an apparently proved wrapper.

PaperLib contributions and completed Lean Pool deposits have different rules;
Lean Pool's role is preserving completed projects, not hosting unfinished proof
holes. License/author attribution and contributor requirements must be checked
for the selected upstream when preparing a concrete contribution.

## 7. Review and cache adapters

Verified tool revisions on the audit date:

- TauCetiTools: `0294088292bc6454776752da87ad3d78b05d4f9a`.
- TauCetiReview: `4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a`.
- TauCetiWorker: `dfaf7d1f8399fe1899a595dc8b79bac1b7de9202`.

`tauceti-tools doctor --conf ./tauceti.toml` is a real configured-project
preflight. `tauceti-review PR_NUMBER --conf ./tauceti.toml` reviews a real PR;
`--conf` alone does not provide an offline local-diff review. `--post` publishes
review output. The official all-GitHub example uses schema 1; schema 2 also
supports Forgejo content repositories, with limitations on companion bindings.
Adapt that official example to an actual repository and validated source-root
layout; this change does not invent an untested TauCeti config for InfoGeometry.

TauCeti's documented cache wrapper is `bash scripts/lake-cache-get.sh .`, using
the `tauceti-public` read service. Inspect the pinned wrapper and Tools revision:
some forwarding scripts obtain Tools at a moving ref. PaperLib has its own
`lake exe cache get` wrapper. Follow each selected checkout's actual cache policy.
The shared cache does not make different toolchains binary-compatible.

Starting TauCetiWorker's work loop can push branches, open/tend PRs and coordinate
reviews. It is an external-action scheduler, not just a local prover. Configure
and start it only for a concrete authorized contribution workflow.

## Primary sources

- [Lean 4.36 release notes](https://lean-lang.org/doc/reference/latest/releases/v4.36.0/).
- [TauCeti policy](https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/AGENTS.md) and [Lake configuration](https://github.com/TauCetiProject/TauCeti/blob/f98bd9c3c208db35fc8f57a4d28b8c152fb83008/lakefile.toml).
- [Polar decomposition roadmap](https://github.com/TauCetiProject/TauCetiRoadmap/blob/460995870b9e2924c3daa2c0f9173da9ed3fc89c/TauCetiRoadmap/OperatorTheory/PolarDecomposition/README.md).
- [PaperLib README](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/README.md) and [contribution workflow](https://github.com/google-deepmind/formal-papers/blob/e40841e338ca701766205118b02a9f4339ceef94/CONTRIBUTING.md).
- [Physlib README](https://github.com/leanprover-community/physlib/blob/a710980296f52359659be8abd30a2b1b3b254713/README.md).
- [Antigravity MCP](https://antigravity.google/docs/mcp/) and [teamwork](https://antigravity.google/docs/teamwork/).
- [MCP stdio specification](https://modelcontextprotocol.io/specification/2025-11-25/basic/transports) and [tool protocol](https://modelcontextprotocol.io/specification/2025-11-25/server/tools).
- [TauCetiTools official configuration example](https://github.com/TauCetiProject/TauCetiTools/blob/0294088292bc6454776752da87ad3d78b05d4f9a/examples/disposable-project/content/tauceti.toml).
- [InfoTree types](https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/InfoTree/Types.html). This rolling documentation is background; the pinned compiler source remains the extraction contract.

Exact source URLs for every catalog lock are stored with that entry. Operational
authority for this repository remains `AGENTS.md`, `RUNBOOK.md`,
`docs/CANONICAL_AGENT_PIPELINE.md` and the executable owners cited above.

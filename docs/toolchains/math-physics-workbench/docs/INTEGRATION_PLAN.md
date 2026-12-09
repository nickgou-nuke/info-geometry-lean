# A common Lean environment for mathematics and physics

**Integration decision record — 8 December 2026**

## Decision

The proposed environment is feasible. A compatible Lean/mathlib 4.36.0 release
cohort already exists across TauCeti, Formal Papers, Physlib, CSLib and
CSLib Frontier. The most useful implementation combines a common task/evidence
interface with several independently pinned Lean workspaces. Migration should
start with small, reusable mathematical owners from InfoGeometry and expand
after a successful end-to-end pilot.

The present deliverable implements offline snapshot inspection, source-root
comparison, pin checks, contribution packets and verification command plans.
It also documents a proposed consumer configuration and adapter contracts
for existing infrastructure. It does not claim that the full environment is
installed, the repository is ported, or any Lean proof was newly verified here.

## 1. Verified compatibility baseline

The stable common compiler is `leanprover/lean4:v4.36.0`, and the matching Mathlib
commit is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The inspected stable release
graph contains the following pins:

| Component | Release / source revision |
| --- | --- |
| TauCeti `v4.36.0` | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| Formal Papers `v4.36.0` | `73c76b4ba5589d4214cc55baeacc7d3984d29c86` |
| Physlib `v4.36.0` | `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2` |
| CSLib `v4.36.0` | `22b39634cb3dc80d829683ad1f65c5680b722309` |
| CSLib Frontier `release-v4.36.0` | `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c` |

Formal Papers already composes Mathlib, TauCeti, CSLib and Frontier in its
[Lake configuration](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/lakefile.toml).
Physlib's release uses the same Mathlib pin. This is strong manifest evidence
for the proposed baseline; importing and compiling the selected cross-library
client is still required. Equal dependency versions do not prove compatible
notation, instances, exports or theorem assumptions.

Published InfoGeometry main was inspected at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. It uses Lean **4.34.1** and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The inspection packets deliberately read that immutable published commit's
Git objects, so uncommitted edits are excluded from their provenance.

Use three workspaces:

1. **Native:** reproduce original results under the existing 4.34.1 pins.
2. **Stable consumer:** migrate selected owners against the exact 4.36 cohort.
3. **Contribution:** validate each proposed upstream patch at the destination's
   current contribution base. Inspected TauCeti main was already 4.37.0-rc1;
   CSLib and Frontier main were 4.37.0-rc2.

Use independent checkouts and separate build outputs. Your repository's existing
policy rejects linked Git worktrees and symlinked Lake roots. A cache entry must
be tied to the actual compiler, dependency graph and source inputs. A common
environment can still offer one editor and one task dashboard across these
workspaces.

## 2. Responsibilities of the projects

| Project | Role in this environment |
| --- | --- |
| Mathlib | Canonical foundational interfaces and reusable general mathematics |
| TauCeti | Integrated mathematical developments directed by reviewed roadmaps |
| TauCetiRoadmap | Mathematical contracts, dependencies and human scope decisions |
| TauCetiReview | Independent adversarial review of a specific contribution |
| TauCetiTools | Project configuration and common integration infrastructure |
| TauCetiWorker | Actual agent worker, task selection, leases and provider adapters |
| Physlib / QuantumInfo | Physics and quantum-information APIs and contribution destinations |
| PhyslibAlpha | A separate, more lightly reviewed physics staging route |
| PaperLib | Reusable theory encountered while formalizing papers |
| Formal Papers period repositories | Complete paper-specific formalization packages |
| CSLib / Frontier | Algorithms, semantics and computer-science formalization |
| Lean Pool | Independent project preservation and maintenance |

The supplied `Vilin97/lean-pool` is a fork; canonical upstream is
[LeanPool/lean-pool](https://github.com/LeanPool/lean-pool). Their inspected pins
differed, so the catalog identifies which repository was actually inspected.

The additional component needed for the TauCeti execution flow is
[TauCetiWorker](https://github.com/TauCetiProject/TauCetiWorker). Its generic
`--conf` interface supports downstream projects. The full public workflow needs
human-owned configuration and repository/CI setup; a TOML file alone does not
provision it. See [the setup manual](https://github.com/TauCetiProject/TauCetiTools/blob/0294088292bc6454776752da87ad3d78b05d4f9a/docs/project-setup.md).

## 3. What InfoGeometry already provides

The source audit found existing raw InfoTree export, context/provenance hashing,
Arango ingestion, declaration graphs, hybrid memory schema, Hive queues,
semantic snapshots and compiler-backed proof sessions. Their presence reduces
the integration work substantially. Runtime availability and end-to-end
behavior remain to be checked on the actual development host.

Relevant owners include `RawInfoTreeExport.lean`,
`batch_raw_infotree_export.py`, `arango_raw_infotree_ingest.py`,
`validate_raw_infotree_export.py`, `proof_session.py`,
`compiler_bridge_client.py`, and `graphrag/hybrid_memory_schema.json`.
The source references and command details are in the memory guide.

There are also existing OpenGauss/Hive contracts and an Antigravity launcher.
These need capability checks: the repository's `opengauss_cli.py` `autoprove`
path returns `INSPECTION_ONLY` with `proof_attempted=False`, and its phase-two
formalization path can return `NEEDS_TYPED_TARGET`. A command name is not proof
that autonomous proving is connected. The Antigravity shim requires a separately
installed runtime. The live compiler bridge provides its own implemented
JSONL methods; adapters must use those actual methods.

Source authority: [canonical pipeline](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/docs/CANONICAL_AGENT_PIPELINE.md)
and [agent policy](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/AGENTS.md).

### A measured source-ownership issue

The generated Git inventory of that published commit found:

| Measure | Count |
| --- | ---: |
| Tracked `.lean` paths across the repository | 58,105 |
| Paths under `lean/InfoGeometry` | 18,308 |
| Paths under `src/InfoGeometry` | 16,856 |
| Matching relative module paths across those roots | 16,658 |
| Matching paths with identical Git blobs | 15,064 |
| Matching paths with different Git blobs | 1,594 |

These numbers describe source inventory, not compiled coverage or unique
theorems. Existing separate build lanes can be intentional. Select one owner
for each contribution; compare divergent copies before consolidation. The
starter packet requires an explicit source root to avoid silently choosing a
different implementation with the same module name.

## 4. Common execution architecture

```mermaid
flowchart TD
  S["Mathematical contracts"] --> Q["Task router and ownership"]
  Q --> T["TauCeti Worker"]
  Q --> O["OpenGauss"]
  Q --> A["Antigravity Teamwork"]
  T --> W["Independent Lean workspaces"]
  O --> W
  A --> W
  W --> V["Compiler, axioms and review"]
  V --> G["Graph and InfoTree evidence"]
  G --> Q
  V --> U["Upstream contribution"]
```

This is the proposed integration topology. Assign one execution owner to each
task. TauCeti Worker can own a contribution round; OpenGauss can own a bounded
proving/paper task; Teamwork can coordinate a broader migration. Map their
external run IDs into common task records. Avoid launching multiple independent
schedulers against the same source files or treating their private memories as
already interoperable.

OpenGauss documents project registration, proving/formalization commands and
swarm tracking in [its upstream README](https://github.com/math-inc/OpenGauss).
TauCeti already lists Antigravity's `agy` as a provider in
[its reference](https://github.com/TauCetiProject/TauCetiWorker/blob/dfaf7d1f8399fe1899a595dc8b79bac1b7de9202/docs/reference.md).
Antigravity documents [Teamwork](https://antigravity.google/docs/teamwork/) and
[MCP](https://antigravity.google/docs/mcp/?tab=cli). These give practical
interfaces for a later shared-memory adapter, but do not establish a common
native task database.

A first adapter should expose only a small, well-defined surface: retrieve a
revision-bound context packet; claim a task; attach a candidate; request the
native verifier; record diagnostics; and attach a reviewer verdict. Keep the
existing mathematical verifier as the authority for checked declarations.

## 5. Shared memory and InfoTree persistence

Use the existing Arango infrastructure for related but typed data. Preserve
four lanes: declaration/elaboration graph, Hive work queue, agent decisions and
text memory, and Alexandria literature. Cross-link them using source and task
identities rather than placing all content in one undifferentiated collection.

Every reusable declaration record should identify repository, commit, source
root, fully qualified name, type fingerprint, Lean version and dependency lock.
Every capture should add the extractor revision, source digest, compiler
context, capture digest and loss status. Every proposal or review should retain
the corresponding input identities. A source change creates a new generation;
old findings remain historical evidence instead of being relabelled current.

Useful relationships include `imports`, `usesDeclaration`, `formalizesClaim`,
`cites`, `checkedBy`, `reviewedBy`, `counterexampleTo` and `supersedes`.
Store whether each relation came from a compiler, source parser, reviewed map,
paper claim or model suggestion. This makes graph retrieval useful for questions
such as which checked lemmas support a target, which assumptions are still open,
and which consumers are affected by an API change.

Vector/text retrieval finds candidate neighborhoods. Exact type/hypothesis
inspection and explicit adapter theorems decide whether results can be reused.
Similarity between the words “modular”, “Grassmann” or “Drazin” cannot establish
an equivalence of their mathematical definitions.

Lean's [InfoTree types](https://leanprover-community.github.io/mathlib4_docs/Lean/Elab/InfoTree/Types.html)
carry elaboration context, syntax, expressions and metavariable information.
An InfoTree-compatible persistence layer must preserve that context and tree
structure, with an extractor matched to each Lean version. It is a custom
persistence contract; it is not a standardized database certification.

The existing exporter explicitly records `fully_lossless=false` and
`loss_audited=true`. Preserve the leakage data. Graph validation, absence of Lean
diagnostic errors, successful owner compilation, axiom checking and mathematical
review are separate pieces of evidence. A valid capture may describe failed or
partial elaboration. The exact commands and distinctions are in the memory guide.

## 6. Preserve the strict proof policy

PaperLib explicitly permits tagged megatheorems backed by private axioms.
Its standard `lake exe axioms` also permits these when their wrappers meet its
policy. A passing PaperLib audit is therefore not sufficient for InfoGeometry's
standard-foundational-axioms-only rule. Sources:
[README](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/README.md),
[audit implementation](https://github.com/google-deepmind/formal-papers/blob/73c76b4ba5589d4214cc55baeacc7d3984d29c86/scripts/Axioms.lean).

For each used/exported declaration, require its actual transitive axiom footprint
to be a subset of `{propext, Classical.choice, Quot.sound}`. Confirm the intended
declarations were covered; an audit of zero declarations proves nothing about
the selected target. Axiom policy, successful elaboration and fidelity to the
informal statement must have distinct status fields.

A bounded audit of eight Drazin, Grassmann and Tomita candidate roots reached
54 PaperLib modules. Their complete PaperLib-only source graph contained no
direct axiom/megatheorem tokens at the inspected current and 4.36 release
snapshots. This is promising source evidence, not an elaborated axiom audit or
a mathematical equivalence proof. The source inventory is included as evidence.

## 7. First contribution: Peirce algebra

The recommended pilot is
`InfoGeometry.OperatorAlgebra.PeirceSpine.Basic`. It directly imports only four
Mathlib modules and works over an arbitrary associative ring with an idempotent
`P`. This makes it a manageable test of API alignment, compiler migration,
semantic review and contribution packaging.

Put `Q = 1-P`, `E(X)=PXP+QXQ`, and `O(X)=PXQ+QXP`. The selected statements are
corner-square zero laws, complementary idempotent projections, the graded
multiplication identities

\[
E(XY)=E(X)E(Y)+O(X)O(Y),\qquad
O(XY)=E(X)O(Y)+O(X)E(Y),
\]

and `[P,[P,X]]=O(X)`. Their source owner and precise declaration names are in the
pilot contract. This is an algebraic target; additional topology, self-adjointness,
physical equations or infinite-dimensional conclusions require their own maps
and proofs.

Before porting, search Mathlib and the destination for equivalent abstractions
and statements. Restate only the genuinely missing results using the native
interfaces. Keep a downstream adapter for InfoGeometry terminology where useful.
TauCeti's [roadmap guide](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/CONTRIBUTING.md)
explicitly welcomes existing formalizations as cited source material, while
requiring a specification that can stand independently of that implementation.

After the pilot, investigate certified generalized inverses, Grassmann/projector
geometry, trace/entropy interfaces, then analytic modular theory. The latter is
more demanding: PaperLib's Tomita developments use complex Hilbert spaces, so
the project's real doubled formulation needs an explicit compatibility theorem.
Retain finite/infinite-dimensional and inverse-existence distinctions.

## 8. Contribution routing and continuing paper formalization

Route generic ring, matrix and operator lemmas toward their most reusable
mathematical home. Conventional physics objects fit Physlib/QuantumInfo or the
Alpha route where its standards apply. Formal Papers already provides a paper
workflow compatible with Antigravity and other coding agents; paper packages
and shared PaperLib results have different destinations. Lean Pool is appropriate
for preserving a coherent independent project.

Use a source-to-statement record for each paper result: exact source version,
statement location, carrier, hypotheses, conclusion, conventions, prerequisites,
known counterexamples and physical interpretation. Classify each dependency as
available, awaiting proof or assumed. Build dependencies in an order established
by actual imports/maps, and retain the boundaries of what was proved.

Contribution rules still differ. Physlib requires human responsibility for
meaning, bibliography and communication with human reviewers. Formal Papers has
its own CLA and source-license rules. These are destination-specific handoff
requirements, not reasons to stop local formalization preparation. See the
[Physlib AI policy](https://github.com/leanprover-community/physlib/blob/master/AI-POLICY.md)
and [Formal Papers contribution guide](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md).

## 9. Execution sequence and acceptance conditions

| Stage | Concrete output | Condition to advance |
| --- | --- | --- |
| Inventory | Pinned owners, root conflicts, dependency packet | Source and target identities unambiguous |
| Reproduce | Original pilot build and axiom receipt | Exact native target succeeds |
| Port | Minimal 4.36 owner and consuming example | Target build, strict axiom gate and semantic review succeed |
| Capture | Bound InfoTree/context generation | Diagnostics and loss status accounted for |
| Share | One agent-neutral task/evidence adapter | Two clients retrieve the same identified evidence |
| Contribute | Bounded patch and roadmap attribution | Destination checks and review pass |
| Expand | Further owner groups and paper tasks | Pilot is repeatable without manual repair of provenance |

Parallelize research and separate source preparation. Route InfoGeometry
compilation through its maintained shared-lock wrappers. They acquire the lock
themselves, so an outer wrapper must not acquire it again. Keep each destination's
own build/concurrency rules rather than imposing a generic worker assumption.

The implementation effort will be driven by owner ambiguity, source migration
errors and mathematical interface mismatches. It cannot be estimated from file
counts alone. The pilot gives a measured basis for deciding the next group.

## 10. What was checked in this delivery

Thirteen Python tests passed. Offline execution against the published commit
reproduced the inventory, generated a one-owner Peirce packet with four Mathlib
boundary imports, generated the native verification plan and correctly reported
the 4.34.1/4.36 mismatch. The proposed consumer TOML parsed successfully. An independent
source review led to fixes for symlink inputs, Git index refreshes, header-only
parsing and path/name collisions.

No Lean toolchain was installed here, so no compilation, resolved combined Lake
lock, compiler axiom receipt or completed port is claimed. No live graph service,
provider session or worker was started. No mathematical port was submitted to
an external library during preparation. This integration PR documents the
plan and starter; existing sources, unrelated changes and caches were preserved.

The next concrete host-side milestone is to reproduce and port the Peirce pilot,
then run one shared-memory handoff using its actual compiler evidence.

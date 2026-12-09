# Discussion and rollout: a common mathematics–physics environment

**Decision record — 8 December 2026.** This PR records the integration plan and a tested offline planning starter. It does not claim that InfoGeometry has been migrated, that Lean proofs were freshly checked, or that an agent/database deployment is running.

## Goal and architecture

Develop one local working environment for formal mathematics motivated by physics: streamline reusable InfoGeometry results, contribute appropriate material upstream, continue formalizing papers, and let different agents share revision-bound mathematical evidence.

Use independently pinned native, stable-consumer and contribution workspaces, connected by a common task/evidence interface. Preserve the native repository and its build policy. One scheduler owns a task at a time; agent coordination must not create concurrent writes to the same checkout or bypass the shared compiler lock.

## Evidence already established

Published InfoGeometry revision `e2aa23c786c63c8992e8936346ed5f7782e4e164` uses Lean `v4.34.1` and mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.

A coherent stable release cohort exists at Lean `v4.36.0`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

| Project | Verified release commit |
| --- | --- |
| TauCeti | `d91980bdc255e6e50506be147ad9bcb88eb9fcc0` |
| FormalPapers | `73c76b4ba5589d4214cc55baeacc7d3984d29c86` |
| Physlib | `7d983883c51c3b2519026b9fff4a1d9d6bc44ad2` |
| CSLib | `22b39634cb3dc80d829683ad1f65c5680b722309` |
| CSLib Frontier | `3edaa3ebf95cb6efbcf06b44c874b0aa74d90b6c` |

These are manifest observations, not a combined-build certificate. Current upstream contribution branches have already advanced beyond this cohort, so each submitted patch needs validation at its destination's actual base.

The source inventory found 18,308 Lean paths under `lean/InfoGeometry`, 16,856 under `src/InfoGeometry`, and 1,594 matching relative paths with different blobs. These counts establish source-ownership ambiguity, not duplicate-theorem or compiled-coverage claims. Contribution packets therefore require an explicit root.

Thirteen Python tests and offline execution against the published revision validate the starter's metadata behavior. Lean/Lake/Elan were unavailable during preparation.

## Ecosystem responsibilities

| Component | Intended role |
| --- | --- |
| Mathlib | Canonical foundational interfaces and general mathematical reuse |
| TauCeti | Integrated developments tied to accepted mathematical roadmaps |
| TauCetiRoadmap | Human scope decisions, specifications and prerequisites |
| TauCetiReview / Tools / Worker | Adversarial review; shared configuration/CI; actual worker orchestration |
| Physlib / QuantumInfo / Alpha | Conventional physics APIs, quantum information and a separate staging route |
| FormalPapers / PaperLib | Continuing paper formalization and reusable supporting theory |
| CSLib / Frontier | Algorithms, semantics and computer-science infrastructure/incubation |
| Lean Pool | Preservation of completed independent formalizations; use canonical `LeanPool/lean-pool` |
| OpenGauss / Antigravity Teamwork | Execution adapters around common tasks and evidence |

TauCetiWorker already supports Antigravity through `--agent agy`. This does not imply shared native memories. Existing InfoGeometry OpenGauss paths include inspection-only or typed-target-required behavior; capability checks remain necessary.

## Shared memory and InfoTree design

Reuse the existing Arango/GraphRAG, Hive, literature and raw InfoTree infrastructure. Keep declaration/elaboration evidence, task coordination, agent decisions and literature as typed lanes, linked through explicit identities.

Records should bind repository revision, source root, declaration/type fingerprint, toolchain, dependency lock, extractor revision and capture digest. Distinguish compiler-derived edges, parsed source edges, reviewed mappings and model suggestions. New inputs create new generations; old successful checks remain historical.

An InfoTree-compatible store must retain tree structure and elaboration context, including expression/metavariable information and capture losses. The existing exporter reports `fully_lossless=false` and `loss_audited=true`; preserve those facts. This is a persistence contract, not an external database certification. Structural capture validity, successful compilation, axiom checks and semantic review remain separate evidence.

## First mathematical pilot

Select `InfoGeometry.OperatorAlgebra.PeirceSpine.Basic` from the published `lean/` owner. It directly imports four Mathlib modules and assumes only an associative ring and an idempotent `P`.

With `Q = 1-P`, the target covers square-zero corner products, complementary even/odd projections, their graded multiplication laws and `[P,[P,X]] = O(X)`. Search destination APIs first, port only missing reusable statements, and retain physics terminology through downstream bridges. No analytic or physical conclusions are added by this pilot.

Require every exported/used declaration's transitive axiom footprint to lie in `{propext, Classical.choice, Quot.sound}`. PaperLib's permitted private megatheorem axioms make its normal audit insufficient for this stricter rule.

## Open work and definition of done

1. Reproduce the native pilot using maintained locked build wrappers.
2. Resolve and commit the stable consumer's actual Lake manifest; compile the minimal port and a consuming example.
3. Record strict axiom coverage, destination lint and independent semantic review.
4. Capture, validate and ingest revision-bound InfoTree evidence with diagnostics and losses retained.
5. Demonstrate two agent clients retrieving the same evidence and handing off one task without ownership conflicts.
6. Confirm the exact upstream target, prepare a bounded attributed patch, and pass that destination's checks and review.
7. Expand to generalized inverses, projector geometry and paper tasks only after the pilot is repeatable.

The first milestone is complete when this sequence is reproducible with recorded source and environment identities. Whole-repository migration, a fully locked agent runtime, live shared services and automatic cross-agent interoperability remain future deliverables.

Detailed source links, contracts, limits and commands are in the
[integration plan](docs/INTEGRATION_PLAN.md),
[memory guide](docs/MEMORY_AND_INFOTREE.md),
[pilot contract](docs/PILOT_CONTRACT.md) and
[TauCeti workflow](docs/TAUCETI_WORKFLOW.md).
See [validation scope](VALIDATION.md) for completed and pending checks.

## Subsequent Cayley–Dickson/chiral intake

The [candidate audit](docs/CAYLEY_DICKSON_INTAKE.md) records the three later
uploads as a subsequent workbench pilot. It identifies different native and
proposed multiplication conventions, congruence versus similarity, and the
conditions needed for transport. Six exact rational examples preserve the
counterexamples. A small covariance/defect contract reuses the native owner;
Lean implementation, compilation and axiom checks remain pending. The Peirce
pilot remains the initial build/port milestone.

## Expanded ecosystem and tooling review

The [ecosystem addendum](docs/ECOSYSTEM_ADDITIONS.md) records twelve additional
library, corpus and registry snapshots and four optional tool interfaces. Exact
source commits, selected dependency pins, license boundaries and unperformed
checks are retained in companion JSON catalogs. They extend discovery coverage;
they do not add dependencies to the proposed stable consumer.

Prioritize a Beam interface evaluation at native 4.34.1 and stable 4.36.0,
followed by a bounded physics proof task. Treat specifications with holes,
registry reports, paper claims, proof artifacts, extracted InfoTrees and
independent semantic reviews as separate evidence. Preserve dependency patches
and per-path licenses when moving a chosen result between environments.

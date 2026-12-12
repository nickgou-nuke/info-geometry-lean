# Operational Intent

> Status: `maintained local guide`
> Source reviewed: 2026-12-02 at `d40faf2c3a`
> See: [README.md](../README.md), [AGENTS.md](../AGENTS.md), [docs/README.md](README.md), [docs/CODEBASE_STATUS.md](CODEBASE_STATUS.md)

This repository is maintained as **code first, prose second**. The live Lean source, `lakefile.lean`, and reproducible validation scripts are the authority; documentation exists to help contributors and agents recover the current code surface without mistaking historical snapshots or exploratory notes for proved theorems.

## Intent

The active repository integrates four coordinated engineering layers:

- **Formal mathematical library (`lean/`, `src/`):** kernel-checked Lean 4 (`v4.34.1`) owner modules, translators, coherence proofs, and native architectural enforcement under `lean/InfoGeometry/Meta/` and `lean/InfoGeometry/Audit.lean`.
- **Verification, audit, and dual-engine tooling (`tools/infra/`, `tools/quality/`, `tools/infra/julia_contracts/`, `src/igf/`):** locked Lean/Lake build wrappers, transitive axiom and vacuity/Pauli seal gates, and Lean-to-Julia contract exporters (`tools/infra/export_lean_julia_contracts.py`).
- **Structural discovery and evolution pipelines (`tools/repository_evolution/`, `tools/alexandria/`, `tools/frontier/`):** declaration-DAG exports, Darwinian repository evolution/phylogeny tracking, Auto-Ontology indexing, Alexandria PDF-to-DAG-brain literature retrieval, and structured theorem-packet workflows.
- **Anti-inflation and closure discipline:** Pauli/OpenGauss anti-cheat checks and epistemic-compiler contracts (`TypedArchetype`) separate proved theorems, conditional bridges, and open closure debt before any claim ascends toward canonical authority.

## Working Rules

- **Lean source owns theorem claims:** Markdown summaries, graph edges, and retrieval hits are navigation aids only.
- **Pauli/OpenGauss anti-inflation gates:** decorative wrappers, assumption-as-theorem shells, and proxy surrogates are blocked before acceptance.
- **Reproducible automation:** Python and Lake scripts own artifact workflows; generated reports under `reports/` and `artifacts/dag/` are timestamped snapshots, not policy.
- **Protected historical material:** `docs/black_books/` and `docs/black_books_refactor/` remain preserved exploration material and are excluded from cleanup rewrites.

## Operational Reading Order

1. [../README.md](../README.md) & [../AGENTS.md](../AGENTS.md)
2. [README.md](README.md) (documentation map and latest verification provenance)
3. [GETTING_STARTED.md](GETTING_STARTED.md) & [CANONICAL_AGENT_PIPELINE.md](CANONICAL_AGENT_PIPELINE.md)
4. [CODEBASE_STATUS.md](CODEBASE_STATUS.md) & [ModuleMap.md](ModuleMap.md)
5. [CATEGORICAL_INFRASTRUCTURE_MAP.md](CATEGORICAL_INFRASTRUCTURE_MAP.md)
6. [RepositoryMemoryMap.md](RepositoryMemoryMap.md) & [GenerativeDiscoveryArchitecture.md](GenerativeDiscoveryArchitecture.md)
7. [DUAL_ENGINE_LEAN_JULIA_PIPELINE.md](DUAL_ENGINE_LEAN_JULIA_PIPELINE.md)
8. [DARWIN_PIPELINE_BLUEPRINT.md](DARWIN_PIPELINE_BLUEPRINT.md) & [../tools/repository_evolution/README.md](../tools/repository_evolution/README.md)
9. [AUTO_ONTOLOGY_AGENT_OPERATIONS.md](AUTO_ONTOLOGY_AGENT_OPERATIONS.md) & [../tools/alexandria/README.md](../tools/alexandria/README.md)
10. [../tools/README.md](../tools/README.md) & [../tools/infra/README.md](../tools/infra/README.md)

## Native Lean Proof Closure Mandate

Replacing temporary witness-gated and external-certificate scaffolding with native Lean proofs remains a top-priority invariant across all owner modules:

- Witness packets, certificate fields, external certificates, and assumption interfaces are temporary scaffolding only—never final mathematical closure or promotion authority.
- Promoted propositions must be discharged by native Lean derivation chains in-repo (`owner -> translator -> Mathlib-rooted proof path`).
- When a native Lean proof is not yet available, record the gap explicitly as open closure debt (`TypedArchetype` non-`.proved` target or documented bucket obligation); never mask debt with prose wording.
- Real progress consists exclusively of replacing temporary hypothesis/witness fields with kernel-checked native derivations.

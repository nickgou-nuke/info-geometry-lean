# Additional ecosystem projects and agent interfaces

Observed **2026-12-08**. Scope: bounded primary-source metadata audit for the existing workbench/PR discussion. This review inspected repository metadata and files at immutable commits, with official websites for discovery and interpretation. It performed **no builds, comparator runs, axiom audits, installations, or writes to the inspected upstream projects**.

Compared catalog: [the existing compatibility catalog](../catalog.json). Its stable baseline remains Lean `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The twelve snapshots below extend its discovery and evidence coverage. They are recorded as candidates; this addendum enables no new Lake dependency.

The companion [structured ecosystem evidence](../evidence/ecosystem-candidates.json) records full 40-character commits, default branches, exact compiler and Mathlib pins, selected anchor dependency pins, immutable source URLs, licenses, and uncertainty. All default branches observed are `main`; no release tag is inferred for these snapshots. Table hashes are abbreviated only for readability.

## Candidate inventory

| Candidate, linked to exact snapshot | Observed toolchain / anchor pins | Recommended role | License evidence |
| --- | --- | --- | --- |
| [Anthropic formal-math](https://github.com/anthropics/formal-math/tree/6bb031d7ecd6f25331359cd20e5d4333f389da9b) | Per-subproject: 4.33.0-rc2, 4.33.1 or 4.34.1 | Corpus; separately reproducible projects | Apache-2.0 + project notices |
| [Anthropic FLT](https://github.com/anthropics/fermats-last-theorem/tree/6e837e75355538c7f80bab5b956861e86c4eacc2) | 4.33.1; Mathlib db584cd6 (v4.33.0) | Archive/source corpus | Apache-2.0 + attribution |
| [DeepMind QuantumComputation](https://github.com/google-deepmind/formal-quantum-computation/tree/489edc7039aa4cdded53724b39ea90e33d2c88b4) | 4.35.0; Mathlib 56a00585; Physlib af04d60b | Optional isolated compile candidate; specifications separate | Software Apache-2.0; other materials CC-BY-4.0 |
| [DeepMind code-verification / libsignal](https://github.com/google-deepmind/code-verification/tree/4cdd81c5efb0751f32b1871545e1c4cb3158473e) | 4.35.0; Mathlib 56a00585; CSLib 5b56df99 | Specialized proof archive and verification-workflow reference | Apache-2.0 code; third-party MIT/Apache/AGPL-3.0 components |
| [OpenAI math](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68) | lean/: 4.34.1; Mathlib d13f23b7 | Manuscript corpus; selected modules from its OAI library | Apache-2.0; dependency/manuscript notices remain relevant |
| [AxiomMath AreaLaw2D](https://github.com/AxiomMath/AreaLaw2D/tree/7768136b2e90d736e5de25a6d857b2ea4fdea7b2) | 4.33.0; Mathlib db584cd6; Physlib a50684a1 | Physics proof artifact, statement/audit map, later port candidate | Apache-2.0 + NOTICE |
| [Yang–Mills group YM](https://github.com/yang-mills-group/YM/tree/319ecd5274241200b27bb5b143a59133fd670ea6) | October subpackage: 4.32.0; Mathlib 81a5d257 | Assessment collection plus dated proof archive | Apache-2.0 + preserved upstream notices |
| [OpenAI YM November archive](https://github.com/yang-mills-group/OpenAI-YM-20261104/tree/c1bb5a5566b2bad9d593980d470439f815895317) | lean/: 4.32.0; Mathlib 81a5d257 | Two named comparator targets, isolated archive | Apache-2.0 |
| [Hex](https://github.com/leanprover/hex/tree/7750a15d0c076fce443ffc84f855a7ecaca0aff7) | 4.35.0-rc3; Mathlib 6b7abb3c; components v0.12.0 | Minimal computational/theory component for a selected use | Apache-2.0 |
| [Meta ATLAS](https://github.com/facebookresearch/atlas-lean/tree/93a63289d84ab09def676712a05959ee40aec4a1) | Root: 4.36.0; exact existing Mathlib/CSLib/Physlib pins | Optional proved-library candidate; graph/workflow reference | Root Apache text + ML-use notice; v1 has distinct restrictive terms |
| [AxiomMath Stacks](https://github.com/AxiomMath/Stacks/tree/0fda22615cc667db43a1f335ab21abba659c976e) | 4.37.0-rc1; Mathlib 6b934b0b | Provenance corpus first; isolated future compile candidate | Lean Apache-2.0; source Stacks text GNU FDL |
| [Palomar Policy](https://github.com/PalomarRegistry/PalomarPolicy/tree/c01ec5db34b5b9be4a2ae9e610f3d2797665c1ec) | No Lean package/toolchain | Registry policy and schemas | CC0-1.0 |

### Project-specific boundaries

**Anthropic formal-math and FLT are different repositories.** The former contains self-contained subprojects, not a root Lake library. Exact subproject pins are in the JSON: `zeta23` uses 4.33.0-rc2/Mathlib `51e6992e…`; `3sum-apsp`, `eth`, `vp-vnp` use 4.33.1/`0df444a3…`; `lattices` and `isp-hilbert-spaces` use 4.34.1/`d13f23b7…`. Its README describes comparator checks, but `lattices` is manual-only in CI and was not submitted to Palomar at the observed revision. This audit does not independently establish its advertised research claims.

The separate FLT repository is explicitly unmaintained and does not accept contributions. It supplies a precisely stated natural-number theorem, `FinalCheck.lean`, a proof map, and source-reported comparator/independent-kernel checks. Those are useful archival evidence and workflow examples; none was replayed here. It is not a proposed contribution destination.

**QuantumComputation has a proved-core/specification boundary.** The Lake file explicitly permits `sorry` in `QuantumComputationSpecs`. Do not turn benchmark challenge declarations into trusted proved results. The `discoveries` branch is separately versioned; only its head was recorded (`a88de8ff65d78af564b2373088ca369dc95f6547`), not its dependency lock. The README says explicit costing of classical computation/control flow is a planned milestone. The main snapshot is a 4.35 candidate, not an already aligned 4.36 dependency.

**The libsignal artifact is DeepMind code-verification.** It contains symbolic and computational proofs for a pinned, compiled AArch64 `libsignal` CLI harness, with detailed trusted-base and deviation documentation. This is more specific than certifying every deployed Signal component or its operating environment. The source models and hypotheses must accompany any extracted theorem. Rust/binary generation is part of the build path. The root LICENSE expressly identifies AGPL-3.0 copied libsignal components and other third-party terms; the whole archive must not be relabeled uniformly Apache-2.0.

**OpenAI math is a mixed manuscript/proof corpus.** Its README explicitly distinguishes verification stages and describes manuscripts as raw research data. The `lean/` package is one large library, with upstream advice to build small portions. Its Lean/Mathlib pair matches the published InfoGeometry native baseline, but this is not a compatibility proof: the Lake code performs compatibility patches on dependencies, and the manifest contains 59 packages. Preserve patch identities as well as repository commits before attempting isolated reproduction. Do not equate manuscript presence, a reasoning summary, or a family headline with a checked theorem.

**AreaLaw2D is a separately maintained formalization of family 265.** Its source maps a specific two-dimensional finite-lattice global-gap result to frozen statements, theorem declarations, comparator targets, and a clause-by-clause statement audit. `Challenge/` deliberately contains stubs. The evidence supports cataloging a scoped proof artifact with its source-reported checks; it does not certify every informal area-law generalization or all three-dimensional targets.

**Yang–Mills records require dates and theorem identities.** The YM assessment collection separates the October submission, group checks, assessment, and later submissions. The November archive names `YangMills.jointExistence` and `YangMills.perturbativeMatching`, with pinned comparator/exporter/sandbox tools in `NOTES.md`. Both the October assessment text and November README expressly exclude a mass-gap result and uniqueness of the infinite-volume limit/vacuum sector. Preserve those limits. No assessment of these large proofs was performed here. The JSON retains November verification-tool revisions as source-reported pins, not installed tools.

**Hex provides component choice.** Its computational libraries are described as Mathlib-free, while correspondence proofs live in separate theory libraries; the full aggregator includes Mathlib. Choose a minimal component for a demonstrated need. The current umbrella's 73-package lock and 4.35.0-rc3 compiler do not establish compatibility with the current workbench.

**ATLAS is the only newly examined root with exact stable-pin alignment.** Its root Mathlib, CSLib and Physlib revisions exactly match the existing 4.36 catalog. This justifies listing it as an optional future build candidate, not adding it to the currently unbuilt combined consumer. `WantedExt` contains targets: `theorem_wanted` neither proves nor assumes its proposition. Names ending in `_holds` or `_refuted` do not establish status. Root proved libraries must not import `WantedExt`. The archived `v1/` uses Lean 4.29.0 and a separate CC-BY-NC-4.0 license with explicit no-training and no-commercial-use conditions. The root LICENSE starts with an ML-development-use notice before Apache text. Preserve these distinctions in ingestion/copy policies; no blanket license inference.

**Stacks exposes review tiers and permanent identifiers.** `StacksCore` is human-reviewed; `StacksFrontier` awaits that review. Both have source-reported kernel checks, but those statuses answer different questions. Stacks/EGA/SGA tags can support provenance links; do not copy the whole underlying GNU-FDL text under the Lean repository's Apache label. Current main is 4.37.0-rc1, and its README warns of a roughly 64,000-module build. The first integration should be bounded metadata retrieval.

**Palomar is a registry and checking contract.** Its [official explanation](https://palomar-registry.org/about.html) distinguishes mechanical proof checks from automated semantic/editorial review and explicitly adds no human editorial approval step. Registration is not blanket endorsement. `PalomarPolicy` is reusable CC0 policy/schema material; it is not the runtime verifier, database, or a Lean mathematical library. Runtime tools and each entry's independent kernels require their own recorded pins. No current policy pin should retroactively reinterpret older registrations.

## Agent execution, Python bindings and retrieval

The [tool evidence catalog](../evidence/tool-candidates.json) records four additional
candidates. Their documented capabilities are distinct from demonstrated local
interoperability. The [Lean FRO roadmap](https://lean-lang.org/fro/roadmap/y4-1/)
identifies Beam and Nerodia as strategic projects; the exact repository snapshots
below provide the narrower current compatibility evidence.

| Candidate and pinned primary source | Intended role | Material boundary |
| --- | --- | --- |
| [Lean Beam](https://github.com/leanprover/lean-beam/blob/af3ebb9e7a45ce788762ce1739c5bd0ec165c647/README.md) | First agent-interface evaluation: CLI/MCP, contextual probes, goals, diagnostics and checkpoints | Beta. Its [validated-toolchain list](https://github.com/leanprover/lean-beam/blob/af3ebb9e7a45ce788762ce1739c5bd0ec165c647/validated-lean-toolchains) includes 4.34.1 and 4.36.0. Upstream-declared validation is not a local integration receipt. Apache-2.0. |
| [Nerodia](https://github.com/leanprover/nerodia/blob/2d8ed9f141a424055603b81673affef32a142eed/README.md) | Optional typed Lean-to-Python computational bindings | Lean >=4.36, shared CPython >=3.14 without free threading, and a compatible C compiler for builds. Limited API; not a ready-made InfoTree/proof-state service. Apache-2.0. |
| [LeanInteract](https://github.com/augustepoiroux/LeanInteract/blob/768e18ebcb5c7ec34d308768a785389eeac37798/README.md) | Alternative Python REPL and structured extraction adapter | Documented support ends at 4.36.0-rc1, which does not establish stable 4.36.0 support. Existing-project use needs a successful build. MIT. |
| [LeanExplore](https://github.com/lean-explore/lean-explore/blob/49fa8c12d3c37bec9407a933ba090765be9a6622/README.md) | Cross-library search through API/MCP or a local hybrid index | Inspected extraction workspaces pin Mathlib/Lean 4.30.0-rc2 and PhysLean/4.29.1; deployed-index freshness was not inspected. Resolve each retrieved hit at the destination revision. Apache-2.0. |

Beam's [compatibility policy](https://github.com/leanprover/lean-beam/blob/af3ebb9e7a45ce788762ce1739c5bd0ec165c647/docs/COMPATIBILITY.md)
and current README describe standalone installation and a path for toolchains
that already bundle Beam. They do not establish that every official Lean
installation includes it. Its CLI daemon and MCP sessions have different
lifetimes. A connection receipt should record the actual running server's
`beam_version`, a successful `lean_sync`, and the selected SDK. Its `save`
operation writes development checkpoints; those writes must follow the
repository's single-owner/compiler-lock discipline and subsequent native gates.

Reuse existing InfoGeometry owners: the
[compiler bridge](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/tools/frontier/compiler_bridge_client.py),
[Pantograph environment identity](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/tools/infra/pantograph_environment.py),
[raw InfoTree exporter](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/DAG/RawInfoTreeExport.lean),
and [local search](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/tools/infra/leansearch_local.py).
An adapter should implement the shared task/evidence contract around those
owners. Adding another execution interface does not itself reconcile memories
or build state. LeanInteract's structured InfoTrees must retain the native
exporter's provenance and loss accounting; an API mode named `full` does not
establish lossless capture.

Keep the initial operational sequence small: reproduce the Peirce pilot;
qualify one Beam connection on each selected exact SDK; feed source retrieval
into revision-bound candidate records; then demonstrate a shared task handoff.
Nerodia can be evaluated separately if a concrete callable computational API
requires it. No tool from this table was installed or run during this review.

## Recommended workbench delta

1. Keep the existing native/stable/contribution lanes. Add these snapshots in a separate evidence index; record `package_subdirectory` because several repositories contain independent packages or archives.
2. Keep claim, theorem statement, proof, manuscript, registry entry, and review record as distinct graph node types. Record source commit/path, statement identity, compiler/lock, effective dependency patches, source/license, audit output, and human review status separately.
3. Give each imported record independent evidence flags: source inspected, build replayed, axioms audited, and statement-to-source reviewed. Every entry in this audit has only the first flag. InfoTree exports add elaboration context; they do not upgrade proof or semantic status.
4. Only after selecting a concrete theorem, reproduce its bounded dependency closure in the original environment, verify actual axiom footprints against the project's standard-axiom policy, and review correspondence to the source before planning a port. Comparator challenge stubs and target declarations never count as completed proofs.
5. For a physics-focused follow-up, select a QuantumComputation or AreaLaw2D statement and its minimum dependency closure. Reproduce its original environment before a 4.36 port. ATLAS root proved modules have the strongest observed version alignment, but any use still needs the file-level license/use decision and proof-status boundary. Hex, Stacks and large proof archives remain optional until a concrete dependency motivates them.

No complete dependency reconciliation, theorem certification, operational memory integration, or automated publication flow is claimed.

## Relationship to the current proof work

The [Peirce contract](PILOT_CONTRACT.md) remains the first native/4.36 build
milestone. The [Cayley–Dickson intake](CAYLEY_DICKSON_INTAKE.md) supplies a subsequent
example of the review discipline: distinguish the actual carrier and operation,
retain countermodels, and require native compilation before promoting a
candidate. Registry entries, source headlines and model-generated derivations
must retain their own evidence level in the shared graph.

The evidence catalogs here record primary-source inspections. The
[validation record](../VALIDATION.md) separates these source observations from
the executed offline Python checks and pending Lean/runtime work.

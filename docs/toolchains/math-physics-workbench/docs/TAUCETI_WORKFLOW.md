# Tau Ceti workflow for the mathematics–physics workbench

Inspected on 8 December 2026. This is a local integration guide, not a record of an installation or a mathematical contribution to TauCeti. No provider sessions, workers, repositories or CI services were started while preparing this package.

## Two working lanes

**Stable dependency lane.** Use Lean `v4.36.0` and the matching mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The catalog records compatible release snapshots of TauCeti, FormalPapers, Physlib, CSLib and CSLib Frontier. TauCeti's `v4.36.0` release is commit `d91980bdc255e6e50506be147ad9bcb88eb9fcc0`. These pins establish dependency alignment; compiling the user's port and its actual combined imports remains a separate requirement. Keep the existing repository's native environment available while migrating bounded dependency closures.

**Contribution lane.** Work in an isolated checkout of the destination's current main branch and its own committed toolchain and manifest. At inspection time TauCeti main had already moved to Lean `v4.37.0-rc1`, and CSLib main was on `v4.37.0-rc2`. A patch that works against the stable lane must therefore be validated again at its upstream target. Record the source commit, target commit, resolved manifest and actual check results. Upstream names and APIs may differ from the stable lane.

Do not share writable `.lake/build` directories between these lanes. Apply the source repository's compiler-lock policy when validating it. Parallel agents can inspect sources and prepare separate changes; compilation still follows the relevant repository's concurrency rules.

## Reuse the existing components

| Component | Responsibility |
| --- | --- |
| TauCeti | Integrated mathematical declarations and proofs |
| TauCetiRoadmap | Human-owned mathematical specifications and scope |
| TauCetiReview | Review engine and adversarial rubrics |
| TauCetiTools | Project configuration, CI, dependency updates and overlap checks |
| TauCetiWorker | Worker scheduling, author/reviewer/fixer phases, job leases and provider adapters |
| FormalPapers / PaperLib | Reusable paper mathematics and the formalization workflow |
| LeanPool/lean-pool | Preservation and maintenance of completed independent formalizations |

The catalog's tooling commits are observations, not a complete Python dependency lock. In particular, inspected TauCetiWorker metadata pins a Review revision but follows TauCetiTools `main`. Lock all transitive tooling dependencies before calling an installation reproducible. The supplied `Vilin97/lean-pool` link is a fork; the catalog uses canonical `LeanPool/lean-pool` and does not invent a release tag for it.

## Apply the workflow to the user's repository

TauCetiTools provides a generic `tauceti.toml` configuration. The official example and setup manual describe the content and roadmap repositories, source roots, human-owned policy, pinned tool versions, upstreams and merge backend. Generate a reference config only in a dedicated setup branch, then review it against the existing repository's layout and checks. Do not copy upstream workflows wholesale or replace the current lakefile merely to match a template.

The supported complete deployment documented upstream uses public repositories. The current user repository was verified public during this audit. Private forks, notes and credentials still need their own handling; changing repository visibility is not part of this package.

Current Worker documentation supports selecting the generic project through `--conf`. A legacy paragraph later in its README still describes the default TauCeti-specific behavior as hardwired; consult the current setup manual and the selected version's `doctor` result when enabling a downstream project.

After installing a reviewed, pinned tool environment, these diagnostic commands inspect setup:

```sh
tauceti-tools doctor --conf ./tauceti.toml --no-extras
tauceti --conf ./tauceti.toml doctor
```

No configuration file claiming a deployed project is supplied here. The content root, roadmap repository and selected services must reflect an actual reviewed deployment.

## Review before publication

The Review CLI defaults to printing a review without publishing it. For an existing PR, substitute its number:

```sh
tauceti-review PR_NUMBER --repo nickgou-nuke/info-geometry-lean
```

This command requires the installed tool and relevant authenticated provider/GitHub CLIs. It may use provider quota even though it posts nothing. Its rubric and project configuration must match the intended review. `--post` publishes and should be selected deliberately. A dry-run review is evidence to inspect; it does not confer upstream approval or certify semantic fidelity by itself.

## Source-guided contribution workers

For a selected, already accepted TauCeti roadmap area, the Worker can use an existing checkout as source material:

```sh
tauceti work --only roadmap --roadmap-only CanonicalArea --source /absolute/path/to/info-geometry-lean
```

`CanonicalArea` must be replaced with a real area whose exact target fits the work. The worker acts through the authenticated account and can create branches, pull requests and comments. This is an example of a future enabled contribution round, not a command executed by this starter package. Start with one bounded round before deciding whether a persistent worker is useful.

Antigravity is already a supported provider through its `agy` CLI:

```sh
tauceti --conf ./tauceti.toml work --agent agy --only review
```

The `agy` provider is explicit-only and subscription-paced. Unlike the default dry-run Review CLI above, a Worker review phase can publish. This provider adapter does not imply automatic compatibility with Antigravity's internal Teamwork task store or memory. A shared memory adapter must exchange explicit task, evidence and artifact records.

## Route mathematical contributions deliberately

TauCeti welcomes roadmaps based on existing formalizations, but asks for mathematical specifications that stand independently of the source implementation. Existing source should be cited as provenance, with hypotheses, conventions, examples and counterexamples made explicit. Human reading and attribution of AI assistance are part of roadmap contribution practice.

Relevant existing roadmap areas include `OperatorAlgebraDynamics`, `VonNeumannAlgebras`, `CStarAlgebras`, `TracesOnCStarAlgebras`, `TraceInequalitiesAndQuantumEntropy`, `QuantumFoundations`, `SpinGeometry` and `SymplecticGeometry`. This list establishes possible destinations; it does not certify that a particular local theorem satisfies a numbered target. Check those exact sections before proposing a new roadmap.

For implementation contributions, current TauCeti policy requires a specific roadmap target or prerequisite, a standalone `Roadmap: CanonicalAreaName` attribution line, a completed quality pass, and one topic per PR. Prerequisite PRs land before dependent PRs; stacked PRs are prohibited. The gates include axiom, module-system, lint, documentation and style checks. Current axiom policy permits only `propext`, `Classical.choice` and `Quot.sound`, and disallows `sorry` and `native_decide`. Source-compatible wrappers retained solely for old downstream APIs are not accepted in TauCeti.

General reusable mathematics can be extracted for TauCeti. Conventional physics constructions can be considered for Physlib under its own review and AI policy. Complete paper formalizations follow FormalPapers' publication-period workflow or Lean Pool's independent-project route. Keep novel physical interpretations in the source project until their mathematical statements and conventional connections are separately established.

## Primary sources

- [TauCeti toolchain tags](https://github.com/TauCetiProject/TauCeti/blob/main/docs/toolchain-tags.md)
- [TauCeti v4.36.0 manifest](https://github.com/TauCetiProject/TauCeti/blob/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/lake-manifest.json)
- [TauCeti agent/contribution contract](https://github.com/TauCetiProject/TauCeti/blob/main/AGENTS.md)
- [Roadmap contribution guide](https://github.com/TauCetiProject/TauCetiRoadmap/blob/main/CONTRIBUTING.md)
- [Generic project setup](https://github.com/TauCetiProject/TauCetiTools/blob/0294088292bc6454776752da87ad3d78b05d4f9a/docs/project-setup.md)
- [Official generic configuration example](https://github.com/TauCetiProject/TauCetiTools/blob/0294088292bc6454776752da87ad3d78b05d4f9a/examples/epsilon-eridani.toml)
- [Worker CLI reference, including agy](https://github.com/TauCetiProject/TauCetiWorker/blob/dfaf7d1f8399fe1899a595dc8b79bac1b7de9202/docs/reference.md)
- [Worker README, including source-guided work](https://github.com/TauCetiProject/TauCetiWorker/blob/dfaf7d1f8399fe1899a595dc8b79bac1b7de9202/README.md)
- [Review CLI and default dry-run behavior](https://github.com/TauCetiProject/TauCetiReview/blob/4a15fa65c66f114125f964c0f1c0d0ffdd3aec5a/REVIEWING.md)
- [Verification receipt semantics](https://github.com/TauCetiProject/TauCetiWorker/blob/dfaf7d1f8399fe1899a595dc8b79bac1b7de9202/docs/verification.md)
- [FormalPapers contribution workflow](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md)
- [Physlib AI policy](https://github.com/leanprover-community/physlib/blob/master/AI-POLICY.md)
- [Canonical Lean Pool](https://github.com/LeanPool/lean-pool)

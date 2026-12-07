# Concrete spinor and Cartan bridges: validation record

## Current acceptance status

**Review draft. Final Lean elaboration and declaration-axiom acceptance are
pending. Publication for review does not certify kernel acceptance or merge
readiness.**

[Draft PR #509](https://github.com/nickgou-nuke/info-geometry-lean/pull/509)
contains this work. Its initial published commit
`ea53b6a99a86e7b5d23dae1edc62893bd7a31c13` had tree
`4290b259082e73c26166d4c86d98d6072d0a856c`, independently read back from
GitHub and matched exactly to the reviewed local source tree. The subsequent
repair snapshot remains subject to fresh compilation and axiom checks.

The source changes have undergone independent mathematical and API review.
The staged proof gate passed for the first integrated source snapshot,
including the two focused Spin-rotor and Weyl-equivariance extensions. Ten
exact canonical mirrors were subsequently added to repair newly reachable
source-lane imports; the enlarged snapshot also passed the staged proof
gate when committed as `a7786edd`.
These source checks do not replace successful Lean elaboration.

## Environment and source provenance

| Item | Exact value |
|---|---|
| Repository | `nickgou-nuke/info-geometry-lean` |
| Canonical base | `e2aa23c786c63c8992e8936346ed5f7782e4e164` |
| Working branch | `codex/concrete-spinor-cartan-bridges-20261207` |
| Lean pin | `leanprover/lean4:v4.34.1` |
| Mathlib pin | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Source date | 2026-12-07 |

The canonical upstream main head was reread during this work and matched
the stated base. Toolchain and dependency pins were not changed. The
Mathlib, Batteries, Qq, Aesop, ProofWidgets, Cli, ImportGraph,
LeanSearchClient, and Plausible checkouts used by the scoped project were
checked against the canonical manifest; their tracked worktrees were clean.

The exact-source compilation project is an independent Lake project using
these pinned dependency checkouts through path requirements. Its own
InfoGeometry sources are byte-identical copies of the selected canonical
`lean/` owners, and its own output directory supplies the project artifacts.
No other search-path entry shadows an InfoGeometry module in that scope.
The external precompiled artifacts and compiler remain trusted dependencies;
clean source revisions alone do not authenticate their build provenance.

## Scope and compiler method

The initial verification scope contained **224 repository modules and
15 targets**, including the changed owners and the named direct consumers.
Its metadata and partial result were preserved before the final scope was
prepared. The user expressly requested that the other workspace build be
allowed to finish; that build has not been interrupted.

Two independently reviewed additions extend the prepared final scope to
**228 repository modules and 17 targets**:

- `Canonical.HestenesNullRotationPolynomial`;
- `Canonical.LorentzianVectorSolderingEquivariance`.

Their additional dependency owners are `Canonical.HestenesSpinAction` and
`OperatorAlgebra.RealWeylAdjointSpinRepresentation`. This extension must be
checked in the subsequent final run; it must not be credited to the initial
partial result.

The initial per-module run used the maintained `execute_locked_lean` API
and the shared repository build lock. Its first owner,
`Core.BilinearFormScaling`, completed. The waiting checker was then stopped
through its own command session, with no second owner counted as checked.
The independently reviewed expanded batch restarted after the earlier
queued session ended without completing the scope. It acquired the maintained
exclusive build lock and checked 178 modules before a requested, clean pause
at a module boundary: **170 passed, four failed, and four were blocked**.
No compiler was interrupted. The result and logs were archived; the axiom
audit correctly remained blocked. This was an incomplete failed attempt,
not acceptance of the 228-module scope.

Four paired source repairs were then integrated:

- a theorem-local `maxHeartbeats 2000000` for the same kernel-checked
  eight-basis-element Jacobi proof;
- a direct `Mathlib.LinearAlgebra.Matrix.Unique` import in
  `Cl55SpinorRepresentationGeneration`, where `Matrix.uniqueEquiv` was
  absent from the imported environment;
- explicit `Matrix.of` construction and multiplication expansion for the
  spin-current frame, plus removal of the opposing Fin comparison rewrites
  from its determinant normalization;
- moving the existing bounded `set_option` wrapper above its theorem doc
  comment in `DiracTripleReality` so that the declaration parses.

The statements and intended carriers are retained. The next exact-source
pass has been started and must complete before these repairs are accepted.
It may reuse only unchanged source/dependency/artifact certificates; no
failed record or source-only comparison is treated as a checked proof.
The batch retains one maintained
exclusive lock through the enlarged closure, the fresh 203-declaration
axiom audit, and the final freshness sweep. It uses the repository's source
resolution, workspace-integrity checks, cached environment, and compiler
invocation construction. Both scoped drivers check:

- the source bytes against the actual canonical checkout;
- exact local import metadata and dependency ordering;
- source and environment hashes;
- recursive dependency certificates;
- `.olean`, `.olean.private`, and `.olean.server` artifact hashes;
- changes in source, dependencies, or environment during elaboration;
- final source and artifact freshness across the completed scope.

A failed or partial overall run is not accepted by selecting individual
records labelled `passed`. The reviewed initial scope metadata is frozen
with the following SHA-256 values:

| Metadata | SHA-256 |
|---|---|
| `order.json` | `66eb3e35873a12835e33907a5fa3ab485c47c78374b48a50a1de7cb73809a240` |
| `dependencies.json` | `3be27d73c2cdaa55191a40489fb9aa796802c90d885f29d4cffbdd7bf364b428` |
| `targets.json` | `db23aebc3f8ae44efe5d5d7dc2dfc648ceef977a7cfd226e1bb438e33c83bc7c` |

The prepared final scope has these separate SHA-256 values:

| Metadata | SHA-256 |
|---|---|
| `order.json` | `349cf5133337bf026678dbad32ac789d2f2fce557cb29177b1b7ae4bf7974fa5` |
| `dependencies.json` | `f108e5996815208bce911359f40b5a4d57616a4f191bdddf89f00f4cd19ed953` |
| `targets.json` | `1f867600e5d369f8882909cfe8236d2bda9d86c187619bec1e8b83782a064f3c` |
| Axiom audit input | `ad8177ebeb7b6fbce4f6216e95c57cf258f93e56097ae2627d3a6df20b5e1e11` |
| Axiom target manifest | `1f41b2644facaf050042c4951c0faf5ee27d46e0744ba86dab6094cad266c5f1` |
| Final batch driver | `4503efa28ad9f07bbaa00b6de89d1f50bf2d60ccb2b4b4db0bf9b2361c37fcb8` |

The axiom parser requires exactly the prepared declaration set, rejects
missing, duplicate, malformed, or unexpected records, and permits only
`propext`, `Classical.choice`, and `Quot.sound`. Previous audit success is
never reused. Overall success requires both complete source-closure
acceptance and a fresh audit with unchanged inputs and output log.

## Checks completed and checks still due

| Check | Current outcome |
|---|---|
| Independent mathematical source review | Completed; exact qualifications are in the contract and source-review documents. |
| Pinned-source API inspection | Completed for the constructions and focused extensions. |
| Whitespace/error scan of staged diff | Passed. |
| Maintained staged proof gate | Passed for the integrated source and for the ten source-lane mirrors. |
| Statistical comment correction | Independently reviewed in both source lanes; only comments and the required leading license header were added or changed. |
| Forbidden proof-token scan of initial 224-module scope | No `sorry`, `admit`, custom `axiom`, `native_decide`, or `unsafe` tokens outside comments. |
| Initial 224-module exact-source compilation | First owner passed; checker stopped while queued; no completed overall run. |
| Expanded exact-source attempt before repairs | Cleanly paused after 178 modules: 170 passed, four failed, four blocked; axiom audit blocked. |
| Repaired 228-module exact-source compilation and axiom audit | Started; complete closure and fresh 203-declaration acceptance remain pending. |
| Additional four-module closure extension | Source-reviewed; final elaboration pending. |
| Public-theorem axiom audit | Prepared for 203 declarations, including both focused extensions; not yet executed. |
| Canonical root build | Initial attempt stopped before elaboration at missing Stacks; three exact path dependencies have since been restored. No subsequent root-build result yet. |
| Independent `src/` lane build | Import graph repaired; elaboration remains pending, with the exact GIFT dependency unavailable. |
| Upstream publication | Draft PR #509 is open with incomplete verification disclosed; applicable integration gates remain outstanding. |

An earlier preliminary compilation passed the generic bilinear-scaling
owner and an earlier revision of the Clifford-readout owner. Its ordinary
`decide` Jacobi attempt hit the default heartbeat limit. The current proof
uses `decide +kernel` with a finite theorem-local budget after the expanded
attempt reached the default limit. Its repaired elaboration and axiom
footprint still require verification. Preliminary results are not counted
as a completed final run.

## Canonical and source-lane boundaries

The scoped project does not establish a successful root/default build or
elaboration of either `Canonical.All` aggregator. The maintained push gate
requires its own applicable canonical and source-lane checks; the scoped
result must not be substituted for that gate.

Changed paired owners have matching `lean/` and `src/` source changes.
An initial audit of the canonical dependency inventory found 15 absent
source-lane counterparts and 37 existing variants. Traversing the actual
source-lane imports while retaining those variants narrowed the necessary
repair to **ten absent owners**. They were copied byte-for-byte from their
canonical Git blobs. No existing variant was replaced for this repair.

The original source aggregator reached 5,497 modules with no missing owners
or cycles. The first draft introduced four newly reachable missing owners;
their dependency closure is now repaired. The resulting working-tree
source aggregator reaches **5,532 existing InfoGeometry modules through
18,362 import edges, with no missing InfoGeometry owner and no cycle**.
This establishes import-graph closure, not proof compatibility or a build.
The two aggregators already differed at the base; each received the same
new imports.

### Pinned path-dependency recovery

Normal independent checkouts restored these documented revisions, with
clean worktrees and no changes to the root toolchain, manifest, or Gitlinks:

| Dependency | Restored revision |
|---|---|
| Stacks | `012108f61d7f92a6ffc35ec3f263b6da5d438125` |
| HomotopyHypothesis | `6766fc567cfbf82a49843c698826c0d6aa47f7b5` |
| Atlas | `34ffed396f376454c1a9b297f3fd74c5c801fb50` |

The configured GIFT revision remains
`e6f3c3ac2140c2324fb2ae029c32233e73aa5e92`. Its configured remote returned
`upload-pack: not our ref`, and the GitHub commit endpoint in the renamed
`Arithmon/K7-Lean` repository returned `422: No commit found`. The inspected
shared checkout and its package/submodule metadata contain no exact copy.
The source-lane package explicitly requires GIFT. An exact checkout, Git
bundle, or object archive is needed to restore its pinned provenance.

Atlas's existing bootstrap revision is now recorded by an actual Gitlink.
The missing Stacks initialization stanza and the Atlas stanza were added to
the submodule metadata. The bootstrap's directory-only test for Atlas's
`.git` was changed to an existence test, which also handles standard
submodule `.git` files. Bash syntax checking and the actual predicate under
directory, file, and absent cases passed. The source URLs, existing
revisions, hydration commands, and provenance checker were preserved.

The maintained path-package preflight accepts Stacks, HomotopyHypothesis,
Atlas, and InfoGeometryCore with these restored inputs and Gitlinks. GIFT
alone fails that preflight. This is path availability and provenance
evidence; it is not external-package compilation or clean-clone CI.

The local Stacks checkout materializes its root configuration and
`StacksCore`. Its unused large `StacksFrontier` working-tree directory is
sparse; the exact pinned Git objects are retained. The inspected
InfoGeometry owners import neither Stacks nor GRR. No complete Stacks or
GRR build is claimed here.

## Initial GitHub CI observations

These observations refer to the initial published head `ea53b6a9` and do
not certify a subsequent repair commit. The inspected failures occurred
before native proof checking:

- [Finite arithmetic/colimit screening](https://github.com/nickgou-nuke/info-geometry-lean/actions/runs/47879723444)
  reported six T17 structure-screen findings in the unchanged
  `CompletedZetaSouriauDInfinityThermodynamics` owner.
- [The Hestenes scoped workflow](https://github.com/nickgou-nuke/info-geometry-lean/actions/runs/47879723690)
  stopped during closure resolution on `JordanKKTData -> Architect`. The
  same unresolved edge was reproduced on the base tree; the relevant source,
  scope manifest, workflow, and resolver blobs were unchanged.
- A Post-Build Quality Gate failed during setup because GitHub could not
  resolve `leanprover/lean4-action`.
- Sorry Gate reported 878 findings in 91 forensic/fixture files, with zero
  Lake-package and zero unclassified findings. This is a tracked-debt screen,
  not a kernel verdict on this change.
- Reviewed PR Integration failed recursive checkout at the unavailable
  `math-inc/OpenGauss` repository, before installing or running Lean.

These are outstanding CI failures. No gate was weakened, no missing external
dependency was replaced by a stub, and no unrelated historical owner was
rewritten to conceal them.

## Mathematical interpretation

The exact carrier, hypotheses, and remaining construction gaps are recorded
in [the theorem contract](CONCRETE_SPINOR_CARTAN_BRIDGES_CONTRACT.md),
[the independent source review](CONCRETE_SPINOR_CARTAN_BRIDGES_REVIEW.md),
[the soldering and supercharge boundaries](SUPERCHARGE_SOLDERING_CONSTRUCTION_BOUNDARIES.md),
and [the Peirce/Maxwell scope](HESTENES_PEIRCE_MAXWELL_SCOPE.md).
The [established-theory map](ESTABLISHED_THEORY_MAP.md) provides the requested
physics, applied-mathematics, statistics, and signal-analysis comparison.

The paired `QuantumRetrodictionInformationGeometry` comments now distinguish
a conditional Cramér–Rao variance lower bound from an estimator upper bound,
and inverse-information determinant scaling from covariance-ellipse area.
The declaration names, statements, and proofs are unchanged. After removing
the new required license-header prefix, removing comments with the maintained
`strip_lean_comments` produced identical before/after strings in each lane,
including the remaining non-comment whitespace, with SHA-256
`bfec880976e7da325217f9ffa096ae06b089cc73c06f760be62f3c5c11bb2139`.
This owner is outside the frozen 228-module compilation scope; the correction
does not alter that scope or supply any new statistical theorem.

In particular, none of these status checks establishes an entropy-derived
Maxwell equation, general spinor polar factorization, spacetime field-equation
existence, or a full-odd-sector four-dimensional soldering equivalence.

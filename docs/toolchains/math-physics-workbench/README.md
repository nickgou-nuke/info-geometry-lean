# Math–Physics Workbench: integration starter

Prepared on 8 December 2026 for `nickgou-nuke/info-geometry-lean`.

This is a working **offline metadata and contribution-planning tool**, plus a
proposed Lean 4.36.0 consumer configuration and implementation guides. It is not
a completed repository migration or an installed agent/database service. The
Python program needs Python 3.11+ and Git; it has no third-party dependencies.

## Use the tool

Run these commands from this package directory, substituting your checkout path:

```bash
python3 workbench.py catalog
python3 workbench.py doctor --repo /absolute/path/to/info-geometry-lean
python3 workbench.py check-pins --repo /absolute/path/to/info-geometry-lean
python3 workbench.py inventory --repo /absolute/path/to/info-geometry-lean --root lean/InfoGeometry --root src/InfoGeometry
python3 workbench.py packet --repo /absolute/path/to/info-geometry-lean --root lean --module InfoGeometry.OperatorAlgebra.PeirceSpine.Basic --out peirce-packet.json
python3 workbench.py verify-plan --repo /absolute/path/to/info-geometry-lean --root lean --module InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
```

Every command reads **committed** Git objects at `HEAD`; use `--rev FULL_COMMIT`
for a fixed snapshot. Dirty edits and untracked files are excluded and are never
silently treated as validated source. Missing objects in partial clones are an
error; this program does not fetch them. `--out` creates a fresh JSON file and
refuses to overwrite existing files.

`check-pins` returns **2** for a mismatch, **0** for matching Lean/mathlib pins,
and **1** for an operational error. The native 4.34.1 repository is expected to
return 2 against the 4.36.0 catalog. Matching pins do not certify compilation.

The import scanner recognizes ordinary dotted module names in the initial
header, nested comments, and module-system import modifiers. It rejects
unsupported import syntax and ambiguous module paths. It is not the Lean parser
or a declaration/axiom extractor. A packet's unresolved boundary can include
external packages or another project source root. Its edges are labelled
`source_header`; compiler-derived graphs belong to the existing native exporter.

## Package contents

| Item | Purpose |
| --- | --- |
| `catalog.json` | Verified native and stable release pins, plus observed tooling revisions |
| `workbench.py` | Read-only Git snapshots, root comparison, pin checks, packets and build plans |
| [Consumer proposal](docs/STABLE_436_CONSUMER.md) | Fenced configuration and import examples for a future independent package |
| [Discussion record](DISCUSSION.md) | Goals, decisions, open questions and rollout |
| [Validation scope](VALIDATION.md) | Reproducible checks and explicitly pending compiler/service work |
| `docs/TAUCETI_WORKFLOW.md` | Dependency/contribution lanes, source-guided Worker, Review and Antigravity |
| `docs/MEMORY_AND_INFOTREE.md` | Existing InfoGeometry graph/export interfaces and proposed shared memory contract |
| `docs/PILOT_CONTRACT.md` | Exact first contribution candidate: generic Peirce corners and grading |
| `docs/INTEGRATION_PLAN.md` | Full architecture, migration priorities, limits and primary sources |
| [Additional ecosystem projects](docs/ECOSYSTEM_ADDITIONS.md) | Twelve library/corpus/registry snapshots and four optional agent/tool interfaces |
| [CD/chiral intake audit](docs/CAYLEY_DICKSON_INTAKE.md) | Convention defects, counterexamples and a subsequent native-owner pilot contract |
| `examples/check_cd_contracts.py` | Six exact rational convention/counterexample evaluations; not Lean proofs |
| `evidence/` | Generated inspection results and the PaperLib source-level axiom screen |
| `tests/test_workbench.py` | Regression tests for provenance, ownership and failure boundaries |

## Validation performed

Thirteen Python tests passed. The tool was also run on published InfoGeometry
commit `e2aa23c786c63c8992e8936346ed5f7782e4e164`: it reproduced the source-root
counts, generated the Peirce packet and correctly rejected the native pin as a
4.36 match. The proposed configuration parses as TOML. Independent source review found
and corrected symlink handling, optional Git index writes, body-lexer handling
and module-path ambiguity.

Lean, Lake and Elan were unavailable in the preparation environment. Therefore
the proposed consumer has not been resolved, no Lean proof has been freshly
compiled, no database was contacted, and no agent runtime was installed. No
mathematical migration was submitted to TauCeti or another external library
during preparation. This PR publishes the integration discussion and starter.
Existing source and build caches were left intact.

The starter includes inspection metadata and original integration
code/documentation, under the repository license. Use each
destination's own contribution rules and the source repository's build wrappers.

## Run the Python checks

```bash
python3 -m unittest discover -s tests -v
```

The tests create disposable fixture repositories; they do not compile Lean or
modify the actual InfoGeometry checkout. They validate the starter's metadata
behavior, not mathematical correctness.

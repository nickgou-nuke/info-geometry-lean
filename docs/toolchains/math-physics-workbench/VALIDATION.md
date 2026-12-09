# Validation scope and reproduction

Recorded on 8 December 2026 for the integration planning PR.

## Completed checks

The Python starter was checked under Python 3.12. It requires Python 3.11+
for the standard-library TOML parser; Python 3.11 itself was not tested here.

| Check | Result and scope |
| --- | --- |
| `python3 -m unittest discover -s tests -v` | All 13 tests passed; fixture repositories exercise metadata identities, explicit source ownership, import-header parsing and failure boundaries |
| `catalog` and `doctor` | Valid JSON; committed native metadata inspected |
| `inventory` | Reproduced the recorded root counts and blob comparisons |
| `packet` | Reproduced the Peirce packet: one local owner and four Mathlib boundary imports |
| `verify-plan` | Reproduced the native wrapper command plan, with `executed: false` |
| `check-pins` | Exit **2**, as expected for native Lean 4.34.1 versus the proposed 4.36.0 baseline |
| Consumer example | Extracted TOML block parses; its Mathlib pin matches the catalog |
| Evidence files | All JSON files parse; the four generated inspection outputs match the recorded evidence |
| Independent source review | Checked pilot declarations/imports, native capture command options and publication wording |

Every source inspection above uses published commit
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. The starter reads committed Git
objects. It does not incorporate dirty working-tree edits or infer proof status
from existing build artifacts.

## Reproduce the offline checks

Run from this directory. Replace `REPO` with an independent checkout that contains
the recorded commit and the required Git blobs. Partial-clone objects must be
made available first; the starter never fetches missing data.

```bash
REPO=/absolute/path/to/info-geometry-lean
REV=e2aa23c786c63c8992e8936346ed5f7782e4e164
python3 -m unittest discover -s tests -v
python3 workbench.py catalog
python3 workbench.py doctor --repo "$REPO" --rev "$REV"
python3 workbench.py inventory --repo "$REPO" --rev "$REV" --root lean/InfoGeometry --root src/InfoGeometry
python3 workbench.py packet --repo "$REPO" --rev "$REV" --root lean --module InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
python3 workbench.py verify-plan --repo "$REPO" --rev "$REV" --root lean --module InfoGeometry.OperatorAlgebra.PeirceSpine.Basic
python3 workbench.py check-pins --repo "$REPO" --rev "$REV"
```

The last command intentionally returns 2. That means the pins differ; it is not
an unexpected test failure. A return of 0 would still certify only pin equality.
Use fresh output filenames if adding `--out`; existing files are never replaced.

The proposed consumer configuration lives in
[STABLE_436_CONSUMER.md](docs/STABLE_436_CONSUMER.md) as fenced documentation.
It is not an executable package registered with this repository's build routes.

## Repository publication gates

This change is documentation and an offline Python helper. It modifies no Lean
owner, native Lake configuration, toolchain pin, hook or gate implementation.
The tracked pre-commit hook and unchanged pre-push hook must run on the prepared
change. Their actual results and final publication commit belong in the PR
receipt, separate from the source-inspection evidence stored here.

The push classifier routes documentation/Python changes without Lean or build
configuration edits through its non-Lean path. A passing result on that path is
not a full root-package build, an axiom audit or a port certificate.

## Evidence boundaries and pending work

Lean, Lake and Elan were unavailable in the preparation environment. The
following remain open:

- Compile the original Peirce owner with the native locked wrapper.
- Resolve and commit a real stable-consumer Lake manifest, then compile the port
  and a consuming example at exact target pins.
- Record per-declaration transitive axiom footprints and nonzero intended
  coverage, then obtain independent semantic review and destination lint results.
- Run a real InfoTree capture, inspect Lean diagnostics, validate its structure
  and retain every loss record before ingestion.
- Demonstrate a stored graph generation and a handoff between two agent clients.
- Resolve and lock agent tooling, observe runtime capability and select a
  confirmed external mathematical contribution target.

The PaperLib evidence is a bounded **source-token/import-graph screen**. It is
not a compiled axiom footprint. The proposed consumer imports only Mathlib's
idempotent API in its example entrypoint and does not exercise all libraries.
No database, provider session or agent worker was started. No mathematical port
was submitted to TauCeti, Physlib or another external library during preparation.
This PR publishes the discussion, integration plan and offline starter.

## Cayley–Dickson intake addendum

`python3 examples/check_cd_contracts.py` completed all six exact rational
evaluations. Its deterministic JSON equals
[evidence/cd-contract-counterexamples.json](evidence/cd-contract-counterexamples.json).
The source formulas, signs and limitations received independent review. Optimized
Python execution is rejected, so disabled assertions cannot emit a checked receipt.
The rejection path was also checked. This script evaluates concrete inputs; it does not compile Lean or establish the
universal candidate statements. The
[intake ledger](evidence/cd-intake-ledger.json) records attachment hashes, the
verified source baseline, countermodels and open proof obligations.

## Additional ecosystem evidence

The two new candidate catalogs record primary-source inspection of twelve
library/corpus/registry snapshots and four tools. Full commits and source URLs
are recorded; selected dependency anchors are not a reconciled lock. Every
external candidate remains unbuilt and runtime integration unverified. No
external proof, comparator, registry check, tool installation or service call
was replayed. Candidate catalog paths are exposed by `workbench.py catalog`.

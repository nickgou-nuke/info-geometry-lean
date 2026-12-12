# Darwin labels and declaration-resolution boundary

## Ontology

- A compiled declaration in `infogeometry.decls` is a code species.
- Its Lean module is its habitat.
- `evo_labels.labels[]` records weakly classified change-event phenotypes on a
  commit. These are multi-label and are not species identities or rank values.

## Multi-label backfill

`evolution_taxonomy.py` already emits one JSONL row per commit with a `labels`
array. `evolution_ingest.py` streams aligned commit/label batches and
upserts `evo_labels` by SHA using document replacement. For a full-history
backfill, generate a fresh label JSONL from the same commit and path streams,
then run the importer **without `--replace`**. Replacement is not required for
the same union-of-refs history and would truncate unrelated evolution data.
Confirm the input streams have matching SHA order before starting ingestion.

Queries should `FOR item IN labelDoc.labels` and count each commit/archetype
pair. Missing label documents or empty arrays are unclassified; do not infer
`Feature Introduction` from absence in the database. The classifier's explicit
default rule remains visible as a `labels[]` entry with its own provenance.

## Commit-to-declaration resolution

The current module-path bridge produces `resolution: "habitat_cohabitation"`.
Its `habitat_churn_share` is only the commit's total churn divided by the
number of declarations in that module. It is not measured declaration churn.
`exact_match` remains false. A module touch cannot establish a declaration's
birth, edit, or peak mutation.

An exact link requires a declaration source span (at least file, start line,
and end line) for the relevant historical tree and an unambiguous overlap with
the changed hunk ranges from that commit's diff. Name mentions and declaration
header regexes are candidate evidence only. Until the historical span and hunk
data are both available, first-appearance and declaration-hotspot reports must
be labeled module-level/cohabitation estimates.

For document lookup, use Arango's document identifier form, for example:

```aql
LET c = DOCUMENT(CONCAT("evo_commits/", edge.commitHash))
```

## Path habitats

`tools/infra/evolution_path_habitat.py` consumes the path JSONL emitted by
`evolution_extract.py --paths-output`. It decodes valid UTF-8 paths directly
and uses the extractor's Base64 field for invalid UTF-8 names. `-C` opts into a
companion per-commit path-context JSONL; the default output contains aggregated
habitat counts only.

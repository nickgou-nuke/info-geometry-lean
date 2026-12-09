# Research statement intake

This adapter brings Formal Conjectures metadata into the local research queue.
It is a discovery and provenance feature: imported statements remain
`source_statement_unreviewed`, their proof state is `not_assessed`, and
`promotionAllowed` is always false. A category such as `research open` is
source metadata; it is not evidence that the Lean statement faithfully captures
the informal problem or that a proof is available.

## Produce a source snapshot

In a separately pinned checkout of
[Formal Conjectures](https://github.com/google-deepmind/formal-conjectures),
run its documented `lake exe extract_names` command after the checkout has been
built. Record the exact source revision and hash the generated JSON file. The
upstream export has a `problems` array with theorem names, modules, categories,
subject codes, pretty-printed statements, docstrings, formal-proof links, and a
`hasSorryFreeProof` field. The adapter retains the latter under `sourceClaims`;
it remains upstream metadata and does not change this row's `proofStatus:
not_assessed`. The tool does not compile or import the upstream repository into
InfoGeometry's Lean environment.

From the InfoGeometry repository root, create a new intake snapshot:

```bash
python3 tools/infra/research_target_registry.py \
  --dataset /absolute/path/to/formal-conjectures/site/data/conjectures.json \
  --source-revision FULL_FORMAL_CONJECTURES_COMMIT \
  --out artifacts/research_targets/formal-conjectures-FULL_COMMIT.jsonl
```

The output is create-only so a later import cannot silently rewrite prior
evidence. Each row binds the source declaration to the exact upstream revision,
whole-dataset digest, normalized-entry digest, category, statement, and
docstring. It preserves source data as discovery metadata and explicitly
disallows promotion.

## Route a candidate into formal work

An imported row is only a lead. Before creating a local Lean task:

1. Locate and read the exact upstream owner source at the recorded revision.
2. Record the informal source, theorem location, carrier, conventions,
   hypotheses, and precise formal statement in the repository's theorem
   contract.
3. Search native Mathlib and InfoGeometry for existing owners and consumers.
4. Have a human review statement fidelity; text similarity and metadata do not
   establish equivalence.
5. Use the existing QMS workflow for a local candidate. Its compiler, vacuity,
   axiom, and statement checks are separate observations; promotion still
   requires semantic review.

TheoremGraph, LeanTrail, GraphRAG, paper registries, and issue lists can improve
discovery and navigation. Their retrieved matches should be attached as
`retrieval_only` evidence with source and query provenance. They cannot change
the target's review status or stand in for a checked proof. External systems
such as Palomar remain independent registries; this repository does not claim
their checks, review, or certification.

# Measuring goal information in Pantograph histories

Use the [training export](../tools/infra/aql/pantograph_transition_triples.aql)
from [Proof N-gram memory](PROOF_NGRAM_MEMORY.md). Keep held-out topics and
their derived sessions outside the training export. From the repository root,
profile the JSON result array for one environment and build.

```sh
python -m tools.infra.proof_ngram_pantograph --traces triples.json
```

Each distinct session and ordered edge triple contributes once. For each pair
of previous request heads, compare the support and empirical conditional
entropy (bits) of the next first word before and after splitting on the goal.
The report gives entropy across all histories and the largest refined support
for `have, have`. Its baseline uses those same triples. The 44 continuations in
the source pilot came from a different sample. A smaller support or entropy on
the training rows alone cannot establish a held-out gain or proof completion.

## Pre-state coordinate

Capture goals with Pantograph's `printExprAST` option enabled. The key uses
the first open goal of `input.goalsBefore`, even when a later command selects
another goal. It never reads that command's goal selection, label or result.

| Field | Value |
| --- | --- |
| Target head | Constant name from the outer `(:c Name)` or `((:c Name) …)` of `target.sexp` |
| Number of goals | `1`, `2` or `3+` |
| Equality or equivalence | True for `Eq` or `Iff`, false for other recognized heads |

Missing ASTs, binders, quoted names and unsupported forms have unknown head
and equality flag. The count bucket still applies. Check `with_constant_head`
against the number of triples before interpreting a split. Pretty-printed
expressions never supply a head. This diagnostic leaves exact retrieval unchanged.

## Check the live query plan

With the repository's declaration database settings and a read-only account,
substitute a training session ID.

```sh
python -m tools.infra.proof_ngram_pantograph --session SESSION_ID
```

The runner requests both the full export plan and an unordered preview plan.
Only the preview can execute. It replaces the final global sort with
`LIMIT 100` and keeps the three-step sequence sort. The cursor requests
a 64 MiB memory limit and a five-second runtime limit. A row limit by
itself cannot bound the number of edges visited. A detected collection
scan skips execution unless `--allow-full-scan` is passed. Inspect the
returned index fields, scan counts, elapsed time and peak memory where
available. A preview is a diagnostic sample.

The writer keys sessions by `ps_` and the SHA-256 digest of the session ID.
Check primary-key access there. For `pantograph_state_transitions`, inspect
the initial filter on `sessionId` and `command` and the two `_from` lookups.
If scans or high fan-out dominate, evaluate persistent indexes on
`[sessionId, command, sequence]` and `[_from, sessionId, command, sequence]`
against representative sessions. The runner creates no indexes and reports
aggregates without tactic text or goals.

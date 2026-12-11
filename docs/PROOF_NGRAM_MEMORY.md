# Causal tactic retrieval

This work translates the deterministic lookup idea in [Engram](https://arxiv.org/abs/2601.07372)
and [Qwen4](https://huggingface.co/blog/qwen4) into a finite formalizer experiment.
A tactic head is the first word of a tactic, such as `rw`. It omits arguments,
rewrite orientation and the proof of applicability.

The [traffic analysis](PROOF_NGRAM_TRAFFIC.md) connects the lookup theorem
to deterministic memory and stochastic routing. It also gives an exact
independence test for sparse count tables and a replayable four-cell witness.
[From sparse counts to checked steps](PROOF_NGRAM_SEARCH.md) adds positive
smoothing, a rectangular Sinkhorn limit, a log-linear blend and a separate
Pantograph replay experiment.

## Theorem contract

In [ProofNGram](../lean/InfoGeometry/Routing/ProofNGram.lean), a finite set of row
identifiers carries two functions, a key available before the next decision and
an observed action. Different row identifiers may record the same action.
For key q the support S(q) is the image of the matching rows under the label
function. Frequency counts rows, while capacity counts distinct labels.

* With the supplied goal feature held fixed, the key uses only actions strictly
  before the decision. A longer suffix determines each shorter suffix.
* A table of capacity k at every address can recover every recorded label
  exactly when each S(q) has at most k elements. The supports themselves give
  a witnessing table. Extra candidates are allowed.
* Forgetting key information can merge label sets. An unfiltered bucket is
  exact on every key precisely when supports are constant on each hash fiber.
  Checking full keys inside an untruncated bucket always recovers S(q).
* Within any fixed group of rows, a shortlist whose members are at least as
  frequent as all excluded labels maximizes the number of hits among lists of
  no greater cardinality. This allows ties and covers the empty group.

The finite-set proofs use Mathlib list operations, cardinalities and finite
sums. [AttentionPolytope.deterministic_readout](../lean/InfoGeometry/Routing/AttentionPolytope.lean)
describes selecting a value at a deterministic address. The new question is
how many different labels a single address must retain. Kernel validity,
equality of goals, generalization and inference speed are outside this theorem.

## Reproduce the source experiment

Use Git and Python 3.10 or newer, with the base revision available locally.
The script streams the committed files under `lean/InfoGeometry` through
`git archive`. Changes in the working tree do not enter the sample.

```sh
base=e2aa23c786c63c8992e8936346ed5f7782e4e164
python3 tools/infra/proof_ngram.py benchmark --rev "$base" --index /tmp/heads.json
python3 tools/infra/proof_ngram.py benchmark --rev "$base" --topic
python3 tools/infra/proof_ngram.py suggest --index /tmp/heads.json apply intro -k 3
python3 tools/infra/proof_ngram.py traffic --index /tmp/heads.json -k 3
```

The suggestion query returns `change`, `rw` and `exact`. The ranking orders observed
continuations by decreasing count and breaks ties alphabetically. Shorter
suffixes fill unoccupied slots without duplicating heads. The frequency
theorem applies within a group. It gives no held-out guarantee for this
backoff policy.

The lexical extractor takes consecutive, equally indented lines beginning
with one of 77 heads. It breaks windows at comments, quoted text, changes of
indentation and selected branching and compound syntax. This heuristic can
miss tactics and count term fragments. Windows may overlap. The file split
assigns a path to the test set when its SHA-256 digest, interpreted as a
big-endian integer, is divisible by five. The separate topic split hashes
the first directory under `InfoGeometry`, grouping root files together.

At the base revision, the scan visits 18,308 Lean files. The file split gives
75,846 training windows and 18,273 test windows from 2,164 contributing test
files. A hit means that the recorded third head occurs among the suggestions.
All three rankers predict the same test positions.

| History | Top 1 | Top 3 | Top 5 | Top 3 hits |
| --- | ---: | ---: | ---: | ---: |
| None | 16.84% | 41.99% | 58.39% | 7,672 |
| One head | 29.20% | 54.25% | 68.01% | 9,913 |
| Two heads | 31.78% | 56.77% | 70.96% | 10,374 |

Removing test windows whose three whitespace-normalized full lines occur
in training leaves 16,586 windows. Top-three recall is 56.63% for two heads
and 43.95% globally. Holding out whole directories gives 55.29% and 40.86%
on 8,347 windows. Related theorems may still cross these splits. Measuring
proof completion would require replay at a fixed time and search budget.

The [Lean audit](../lean/InfoGeometry/Routing/ProofNGramAudit.lean) checks
startup histories and two literal sets of continuations. For `have, have`
the training set contains 6,873 occurrences and 44 distinct heads. Lean
checks the minimum budget for the finite literal. The Git extraction and
the link from the literal to the observed data are separate checks. To
compare the literal with the file-split export, run the following from
the repository root after creating the index above.

```sh
python3 - <<'PY'
import re
from pathlib import Path
from tools.infra.proof_ngram import load_table

revision, table = load_table(Path("/tmp/heads.json"))
assert revision == "e2aa23c786c63c8992e8936346ed5f7782e4e164"
audit = Path("lean/InfoGeometry/Routing/ProofNGramAudit.lean").read_text(encoding="utf-8")
literal = audit.split("def haveHaveLabels : Finset String :=", 1)[1].split("}", 1)[0]
labels = re.findall(r'"([A-Za-z_]+)"', literal)
assert sorted(labels) == sorted(table["have", "have"])
assert {"change", "rw", "exact", "simp"} <= set(table["apply", "intro"])
PY
```

## Optional Pantograph data

See [goal features and query plans](PROOF_NGRAM_PANTOGRAPH.md) for
the pre-state coordinate, its coverage and the bounded preview command.

The [read-only query](../tools/infra/aql/pantograph_transition_triples.aql)
uses the [existing writer](../tools/infra/pantograph_arango_stream.py).
Bind `@sessionId` to one training session with both fingerprints and export
the result rows as a JSON array. Keep whole evaluation families and their
derived traces out of training. No database connection is needed for the
source experiment or the tests.

The query follows three increasing `goal.tactic` transitions through connected
states in one session, so other branches may be interleaved. It checks the
request, response and state documents. Only the first two tactic strings and
the goals before the third request supply features. The third tactic is the
label. One request may contain a script and success can leave goals open.

```sh
python3 tools/infra/proof_ngram.py suggest --index /tmp/heads.json apply intro -k 3 \
  --traces train.json --goals goals.json --environment "$ENV_ID" --build "$BUILD_ID"
```

Provide the current, nonempty goals array in `goals.json`. The adapter
matches sorted-key JSON, both fingerprints and the preceding two first
words. It counts each session and edge triple once. This can miss equivalent
goals with different local names. The results show trace counts separately
from source counts. No retrieval code runs a tactic or writes to ArangoDB.

In a formalizer, use this after a whole-target replay miss. Recheck the full
state before ranking and truncation. A coarse shape key can lose binder
identity even before hashing, as in [mapToShape](../lean/DAG/Indexer.lean).
Instantiate premises from the available declarations, replay on an isolated
copy of the state and require a kernel-checked final declaration. This PR
leaves the production search loop unchanged.

## Validation

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Routing.ProofNGram InfoGeometry.Routing.ProofNGramAudit
python3 tools/infra/run_locked_lean.py --exclusive-lock --check-files \
  lean/InfoGeometry/Routing/ProofNGram.lean \
  lean/InfoGeometry/LLM/ProofNGramSmoothing.lean \
  lean/InfoGeometry/Routing/ProofNGramAudit.lean -- -DwarningAsError=true
python3 -m unittest discover -s tests/infra -p 'test_proof_ngram*.py' -v
```

The audit prints axiom dependencies. The Python unit tests use synthetic sources,
trace rows and protocol replies. The optional proof-state replay runs
independently of the live AQL check. The production search loop is unchanged.

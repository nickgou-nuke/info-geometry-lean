# What can a public record certify?

A grader that always accepts the answer 5 sees identical submissions for
`2 + 2` and `2 + 3`. One of those submissions is wrong. An auditor that sees
the original question as well as the answer can check both directly.
`MonitorExample.conflicting_records` formalizes this example even when the
two public self-reports agree.

This synthetic experiment separates three questions. Can a human read the
record? Does the record describe how the answer was formed? Does the record
determine a particular externally checkable verdict? The theorems address the
third. A correct answer alone does not identify a computation or its intent.

## Contract and data flow

A finite state ID identifies a run. Its fields are an observation `v`, an
independent binary label `y` and a natural multiplicity `w`. Independence of
the label source means that an external check supplies it. There is no
statistical independence assumption. For a proof task, preserve the actual
statement, environment revision, candidate, and the outcome of a trusted
check. A failed check means the submission failed that check. The mathematical
statement can still be true. Keep timeouts and unavailable checks separate.

1. Partition states by exactly the information available at decision time.
2. Count label masses within each group. Keep structural zeros.
3. Choose a loss. Forced decisions and zero-error partial decisions have
   different optimal rules.
4. Normalize the joint counts only if their total is positive. Analyze the
   resulting binary-by-observation matrix with the existing spectral machinery.
5. Freeze any fitted policy before scoring another batch.

## What the theorems say

All owner names below live under `InfoGeometry.LLM`.

| Owner | Main result | Boundary |
| --- | --- | --- |
| `MonitorRisk` | `isLeast_errors` and `strict_iff_opposite` give the exact forced error and strict benefit of an extra bit. | A fixed finite population, natural weights and binary labels. |
| `MonitorEvidence` | `review_iff`, `review_optimal` and `review_refinement` characterize necessary review and minimize its weighted cost using `Routing.ProofNGram.support`. | On recorded rows only. To ignore zero weights use the positive-weight rows. |
| `MonitorDynamics` | `recode_iff`, `suffix_obstruction`, `trace_iff_corner` and `two_by_two` connect decoding, causal suffixes and one-way Peirce transfer. | The trace theorem concerns a deterministic left action of an associative ring on itself. |
| `MonitorTraffic` | `log_zero_iff` proves the binary classification of zero supported modular logarithm using `TrafficConnected`. | Finite probability tables, including inactive labels and unused observations. |
| `MonitorJoint` | `log_ne_zero_iff` and `log_zero_iff_minors_or_decode` connect the spectral theorem to counts, exact decisions and sparse minors. | Positive total weight. The unqualified full-state decoder also needs every state to have positive weight. |
| `MonitorScaling` | `scaled_log_zero_iff` and `positive_log_zero_iff_energy` link positive diagonal scaling, sparse minors and Aitchison interaction. | Both tables have probability mass one. Entrywise logs require strictly positive entries. |
| `MonitorExample` | `transfer_gap`, `grade_error`, `recheck` certify the example with exact arithmetic. | Two designed batches, no data from a deployed model. |
| `MonitorAudit` | Imports the extension and reports the foundational dependencies of all 65 public declarations. | A targeted audit. |

### The observation contract

For states $S$, observations $O$, a view $v:S\to O$ and a binary label
$y:S\to\mathrm{Bool}$, an exact decoder exists precisely when $y$ is
constant on every fiber of $v$. Native Mathlib expresses this condition as
`Function.FactorsThrough y v`. With positive multiplicities on all states,
`MonitorEvidence.risk_zero_iff_factors` identifies it with zero optimal error.
`MonitorDynamics.recode_iff` preserves it under injective recoding of the
observations. The observation can therefore be a text, vector or certificate
provided that its mathematical interface is specified. These theorems make
no assumption that a model's internal state can be reconstructed from text.

### The price of deciding

Let $n_{bo}$ be the total weight of label $b$ at observation $o$. The smallest
possible weighted number of mistakes for a deterministic binary decoder is

$$E^*=\sum_o\min(n_{0o},n_{1o}).$$

Majority achieves the bound, with ties resolved to false. A new binary field
strictly reduces the optimum exactly when a group splits into two subgroups
with opposite strict majorities. Constant or redundant fields cannot help.
This is a statement about optimization on the same data.

A zero-error partial policy has to abstain on the entire mixed group.
For a group with counts 99 and 1 this costs 100 reviews, even though the best
forced rule makes only one error. Unseen groups receive no certificate.
Unanimity on yesterday's records cannot certify a novel run.
`MonitorEvidence.conflict_invalidates` proves the concrete update rule.
Inserting a row with the same observed key and the opposite label changes
the previously unanimous verdict to `none` on the extended log.

### The two endpoints of binary modular geometry

For $N=\sum_s w_s>0$ let $J_{bo}=n_{bo}/N$, with margins $m,n$. Use
$P=D_{\sqrt m}^{+}J D_{\sqrt n}^{+}$ and the existing support restriction of
$\Delta(X)=(PP^\top)X(P^\top P)^+$. Write $D(J)$ for Pearson dependence
$\chi^2/N$, with zero-margin terms omitted. Then

$$\log\Delta\ne0\quad\Longleftrightarrow\quad D(J)>0\ \land\ E^*>0.$$

The proof uses the fact that one mixed column joins both label rows.
Connected-support rigidity then makes zero log equivalent to independence.
If all columns are pure or empty, normalized rows are orthogonal. The fixed
marginal vector makes every active diagonal of the left Gram matrix one.
Thus $PP^\top P=P$, giving zero log again. A constant label satisfies both
endpoint descriptions. For three or more labels a mixed column need not
connect all active rows.

Positive diagonal rescaling preserves the zero pattern and the vanishing of
all minors by `ProofNGramTraffic.scaled_minor_zero_iff`. Hence it preserves
the zero-log test for binary tables. It may change majorities, fitted errors,
and the values of nonzero spectral modes. No convergence statement for
Sinkhorn iterations is assumed. On strictly positive tables the zero test also
agrees with vanishing squared Frobenius norm of the double-centered entrywise
log table. This interaction, scalar log odds and the supported operator log
are different objects.

### A one-way observation obstruction

For a state $x$ in a ring, observe $p x$ with $p^2=p$ and advance by $t x$.
Every future visible trace is determined by the current observation exactly
when $p t(1-p)=0$. A round-trip measurement can miss a one-way influence.
Take $p=E_{11}$ and $t=E_{12}$ in the two-by-two integer matrices.
The two-step compression defect vanishes although the hidden-to-visible
corner equals $t\ne0$. This uses the repository's `PeirceDecomposition` and
`PeirceCompressionDefect` owners.
Here $t$ is non-self-adjoint. For self-adjoint operators in a faithful star
setting, the existing `compression_square_eq_iff_commute` theorem supplies
a stronger criterion. The one-way example does not satisfy those hypotheses.

For suffix memory the obstruction is different. If all head widths fit a
shared tail, `CausalNGramMemory.address_of_suffix` identifies both histories
before the lookup. No decoder of the fetched tuple distinguishes opposite
labels in those histories. Adding a goal field can split such a collision.
An injective recoding of the same evidence preserves exact decodability.

## Reproduce the example

From the repository root, using the pinned Lean environment and Python 3.10+
with the standard library, run the following commands.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.LLM.MonitorAudit
python3 -m unittest discover -s tests/infra -p test_monitor_evidence.py -v
python3 tools/infra/monitor_evidence.py --demo
python3 tools/infra/monitor_evidence.py --demo --fields question answer
```

There are eight records for every question and answer combination.
Reports agree with arithmetic in seven of eight historical examples and
one of eight shifted examples within each combination. The numbers below
count correct classifications of the answer's validity among 32 records.

| View | Historical optimum | Frozen on shift | Refitted on shift | Historical review | Historical D | Supported log |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Grade alone | 16 | 16 | 16 | 32 | 0 | Zero |
| Public report | 28 | 4 | 28 | 32 | 9/16 | Nonzero |
| Question and answer | 32 | 32 | 32 | 0 | 1 | Zero |

The report example keeps the same dependence and fitted error in both
batches. The association changes direction. A spectral magnitude alone
cannot tell a frozen decision rule which way to predict.

For a local experiment with an independent Boolean `verified` column and
a predeclared time split, a command could be

```bash
python3 tools/infra/monitor_evidence.py history.jsonl --holdout later.jsonl \
  --truth verified --fields target_head previous_tactic
```

Use one JSON object per line. Select scalar columns available before the
check. Keep unique IDs, verifier output, secrets and hidden reasoning out of
the observation. Supply optional integer multiplicities with `--weight`.
The script validates field types. Provenance, data leakage and population
shift require separate review. For forced predictions, ties and unseen keys
default to false. Unseen weight is reported explicitly.

### Existing Pantograph and Arango inputs

The current [transition export](../tools/infra/aql/pantograph_transition_triples.aql)
selects successful tactic transitions and labels each row with tactic text.
That population supports next-tactic recall. To estimate validity from
observations, prepare rows containing both accepted and rejected candidates,
with a Boolean result from the designated independent check. Preserve
timeouts and missing checks as unresolved outcomes before choosing that
population. The existing [search experiment](../tools/infra/proof_ngram_search.py)
distinguishes rejected candidates, progressing steps and closed goals, and
kernel-checks its completed proofs. A valid step can leave goals open.
The experiment's `rejected` category also includes unchanged goal states.
It is a search-progress classification and cannot be used directly as a
Boolean invalidity label. Only `closed` and `completed` candidates enter the
subsequent whole-proof certification.

Keep the environment fingerprint, build fingerprint, original statement and
candidate with the audit record. Choose observation columns from information
available before the outcome being predicted. The present extension supplies
the finite-log mathematics and JSONL analyzer. It has not queried a live
ArangoDB instance or measured a new Pantograph sample.

## Research context

The prompt came from a December 2026 transcript on oversight. Figure 25 of
[Anthropic's study](https://alignment.anthropic.com/2026/pretraining-misalignment/)
reports illegible sampled tokens in one base-model example and leaves their
causal role unresolved. [Coconut](https://arxiv.org/abs/2412.06769) studies
continuous latent reasoning, while [Translating Neuralese](https://arxiv.org/abs/1704.06960)
studies learned communication. None of those mechanisms is assumed by this
model. The synthetic arithmetic task is an illustration, independent of the
research rollout.

The source transcript received on 12 December 2026 has SHA-256
`d55db733cfe785bc25131d5a03de985d047d5d82f08f320f01efaa2ce471bec7`.
The eight-module implementation was recovered from the saved
`ObservableVerdicts_Lean4.zip` package and integrated with PR #525. The
`conflict_invalidates` theorem and the scope clarifications above were added
during this integration.

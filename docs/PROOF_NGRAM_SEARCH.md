# From sparse counts to checked proof steps

The [traffic layer](PROOF_NGRAM_TRAFFIC.md) answers which actions were
recorded. The [smoothing bridge](../lean/InfoGeometry/LLM/ProofNGramSmoothing.lean)
answers which aspects of their relative frequencies survive balancing.
The search experiment below measures which concrete actions actually work.

## Mathematical contract

For a finite observation type $X$, map observation IDs to keys and labels by
$a:X\to B$ and $f:X\to E$. Keep repetitions as distinct IDs. With a flat
pseudocount $\varepsilon>0$, put

$$
M_{be}=\#\{x:a(x)=b,\ f(x)=e\}+\varepsilon.
$$

* `smoothCounts_gt_prior_iff` recovers membership in `ProofNGram.support`
  by testing $M_{be}>\varepsilon$. The entrywise right limit has exactly
  the original positive support (`smoothCounts_limit_support`). The support
  of every strictly positive approximation is full.
* For positive row and column targets of equal total mass,
  `smoothCounts_convergence` uses the existing rectangular
  `exists_sinkhorn_limit` to obtain a positive limit $N$ with those
  marginals. At every complete iterate and at the limit,
  $N_{be}=u_b M_{be}v_e$ for positive factors. The square, unit-marginal
  specialization `smoothCounts_log_iterate_contrasts` uses the actual
  `FiniteLogSinkhorn.sinkhornMatrix` with log scores. The rectangular
  experiment does not pad the data into a square.
* `SameContrasts` combines `TableBalancing.oddsRatio` with
  `BipartiteLogCoupling.interaction`. The factors cancel in each
  four-cell ratio. Double centering removes the additive row and column
  terms from the log table. Both comparisons use **smoothed** counts.

$$
\frac{N_{ij} N_{kl}}{N_{il}N_{kj}} =
\frac{M_{ij} M_{kl}}{M_{il}M_{kj}}, \qquad
H_B(\log N)H_E=H_B(\log M)H_E.
$$

Here $H$ is the uniform centering matrix. The log is entrywise. With
$P$ and $Q$ the respective row conditionals, the normalized geometric blend
has a particularly simple form.

$$
R_{ij}(\alpha) =
\frac{P_{ij}^{1-\alpha}Q_{ij}^{\alpha}}{\sum_l P_{il}^{1-\alpha}Q_{il}^{\alpha}}
= \frac{M_{ij}v_j^\alpha}{\sum_l M_{il}v_l^\alpha}.
$$

`blend_row` proves positivity and normalization. The proof of
`smoothCounts_blend_contrasts` factors the row normalizer into a positive
row gain and proves that the same two invariants hold. Changing a
column gain can reverse a ranking. Balanced gains depend on the entire
matrix and the prescribed marginals. They need not be inverse document
frequencies or a PMI correction.

These results give no convergence guarantee at zero smoothing. Exact
positive diagonal scaling of a sparse table requires compatible marginals
with the **same** support. Allowing positive cells to disappear can give
a feasible transport plan without a finite positive scaling. For example,
a triangular two-by-two matrix with three positive entries can support a
diagonal doubly stochastic plan, but positive diagonal factors cannot erase
the off-diagonal entry.

## Three rankings, one training split

Run from the project root. The index is [the original two-head
index](PROOF_NGRAM_MEMORY.md), including the original split assignment.

```sh
rev=e2aa23c786c63c8992e8936346ed5f7782e4e164
python3 tools/infra/proof_ngram.py benchmark --rev "$rev" --index /tmp/heads.json
python3 -m tools.infra.proof_ngram_balance --index /tmp/heads.json
python3 tools/infra/proof_ngram.py benchmark --rev "$rev" --topic --index /tmp/topics.json
python3 -m tools.infra.proof_ngram_balance --index /tmp/topics.json
```

The evaluator reconstructs the training rows from Git and checks them
against the index. Each policy uses the same observed action alphabet.
The empirical order is unchanged by adding 0.1 to every cell. The
balanced policy alternates row and column normalization to uniform
marginals, checking both relative mass errors against $10^{-13}$. The
blend uses $\alpha=1/2$. Ties after rounding conditional probabilities
to 12 decimal places break alphabetically. Report coverage separately.
Unseen histories are excluded from this lexical comparison. All labels on
seen histories remain in the denominator, including unseen actions.

Training entropies use raw counts weighted by the number of observations.
The corpus lacks a verified per-module human or pipeline authorship label.
Topic splitting limits one form of leakage. It cannot remove repeated
templates across topics or identify the origin of those templates.

### Lexical results at the reference revision

| Held out | Matched windows | Policy | Top 1 | Top 3 | Top 5 |
| --- | ---: | --- | ---: | ---: | ---: |
| Files | 18,250 / 18,273 | Empirical | 31.781% | 56.636% | 70.712% |
| Files | 18,250 / 18,273 | Balanced | 20.756% | 39.753% | 54.674% |
| Files | 18,250 / 18,273 | Blend | 29.814% | 54.532% | 67.260% |
| Topics | 8,308 / 8,347 | Empirical | 31.103% | 55.164% | 67.898% |
| Topics | 8,308 / 8,347 | Balanced | 21.834% | 36.471% | 51.336% |
| Topics | 8,308 / 8,347 | Blend | 28.984% | 51.204% | 63.938% |

The original source pilot used suffix backoff and scored all windows.
Here the fixed alphabet and matched histories isolate the ranking change.
The file split has 595 histories and 67 observed actions. Its 75,846 training
windows give $H(A)=4.1650$ and $H(A\mid K)=3.2170$ bits. The 6,873
`have, have` windows have 44 distinct labels and entropy 2.6910 bits.
The largest support therefore need not be the least predictable history.
The topic split has 591 histories and 66 observed actions. Its 85,772 training
windows give 4.1569 and 3.2250 bits respectively. The balancing routine
took 25 and 26 full iterations for the two splits. Neither uniform balancing
nor the half blend improved lexical recall at any of the three budgets.

## Paired proof-state replay

The external [Pantograph checkout](https://github.com/leanprover/Pantograph/tree/92d4818a4b343d7be293731e03359a19e8082626)
is optional. Use the **same compiler as this project** to build its Repl
library from the project root. Its own toolchain file names an earlier
release. The project manifest and compiler pins stay unchanged.

```sh
git clone https://github.com/leanprover/Pantograph.git /tmp/ngram-pantograph
git -C /tmp/ngram-pantograph checkout 92d4818a4b343d7be293731e03359a19e8082626
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock Repl -- -d /tmp/ngram-pantograph
python3 -m tools.infra.proof_ngram_search --index /tmp/heads.json --pantograph /tmp/ngram-pantograph
python3 -m unittest discover -s tests/infra -p 'test_proof_ngram*.py'
```

The first four states reproduce the statements and first two tactic lines
of the following file-holdout theorems at the source revision. The fixtures
introduce the binders explicitly and load a common Mathlib environment.
They omit the original surrounding declarations.

| File under `lean/InfoGeometry` | Theorem |
| --- | --- |
| `Canonical/PolarizedWeylDiracLorentzColorBridge.lean` | `scalar_cos_two_half`, `scalar_sin_two_half` |
| `External/Auto/CauchyHorizonBoseCondensate.lean` | `sum_two_squared_amplitudes_nonnegative` |
| `InformationGeometry/KMSThermodynamicIdentity.lean` | `log_bound` |

Twenty additional controls test elementary arithmetic, order and logic.
This is a small diagnostic set, selected for replayability. It is not a
random sample of the repository. Run it with a trusted local checkout.
The only execution inputs are fixed test cases, an allowlist of bare tactics
and simple local premise templates for `exact`, `apply` and `rw`. The `ring`
and `abel` templates expand the same two Mathlib alternatives directly,
omitting the editor suggestion that expects a source file. Any Pantograph
panic invalidates the run, even on a zero exit code. No retrieved
script or arbitrary string from the index runs. In particular there is no
template for synthesizing a useful new `have` premise.

The ranker filters each order to the same available concrete candidates.
A history absent from training gets global order for all policies. Each
distinct state and tactic pair runs once, always branching from the same
pre-state. The evaluation reuses this result for every matching policy and
budget. It tries all $k$ candidates independently, even after a success.

| Metric | Meaning |
| --- | --- |
| `progress` | Pantograph succeeded and the visible sequent changed, ignoring fresh IDs |
| `verified` | These attempts closed directly or with the fixed residual solver, and the complete theorem passed Lean and its axiom audit |
| `closed` | These attempts discharged all goals in one candidate step and passed the same audit |
| `states_closed` | Distinct starting states with at least one immediate closure among the first $k$ |

A changed sequent can be unhelpful. An uncompleted step receives no kernel
credit. Every credited script is compiled again as a theorem outside
Pantograph. The run fails on a missing certificate or a dependency outside
`propext`, `Classical.choice` and `Quot.sound`. These measurements concern
a fixed budget of candidate attempts. They measure neither elapsed search
time nor full-proof generation from unassisted statements.

The [pre-state coordinate](PROOF_NGRAM_PANTOGRAPH.md) is measured separately
on fixed reference actions. It never selects the action used to predict
itself. Projecting a joint key to its history gives
`goal_refinement_card_le` from `support_subset_coarsening`. This is a weak
inequality. Even a perfectly recovered target head can leave many different
labels in the same bucket. A change in suffix length is a different
projection, covered by `longer_history_card_le`.

### Results for the 24 starting states

The run checked 42 distinct completed scripts across the union of candidate
lists. The state counts below deduplicate proofs of the same starting goal.
The attempt columns intentionally count every candidate in the budget.
Twenty-two histories were seen in training and two used global fallback.

| Budget | Policy | Attempts | Changed | Verified | Immediate closures | States closed / 24 |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 1 | Empirical | 24 | 6 | 6 | 3 | 3 |
| 1 | Balanced | 24 | 8 | 6 | 5 | 5 |
| 1 | Blend | 24 | 3 | 3 | 2 | 2 |
| 3 | Empirical | 72 | 19 | 18 | 12 | 10 |
| 3 | Balanced | 72 | 23 | 19 | 13 | 10 |
| 3 | Blend | 72 | 19 | 17 | 13 | 9 |
| 5 | Empirical | 120 | 32 | 30 | 22 | 13 |
| 5 | Balanced | 120 | 36 | 29 | 23 | 11 |
| 5 | Blend | 120 | 35 | 28 | 20 | 11 |

On the four reconstructed goals alone, the three-attempt counts of states
closed were 1, 2 and 2 in table order. On the controls they were 9, 8 and 7.
At three attempts the balanced policy completed more candidate proofs overall
but closed the same number of distinct starting states as the empirical
policy. At five attempts empirical ordering covered two more states.
This pilot does not justify switching the default policy.

Pantograph exposed constant heads on 21 of 24 states. The seven fixed
`have, have` examples have six reference actions. The largest of the four
goal-key supports has two actions. Across all fixtures, empirical conditional
entropy fell from 1.819 to 0.563 bits. These values describe only this
constructed sample. The 6,873 lexical training windows have no captured
pre-states in the source index, so their 44-way ambiguity remains an open
measurement. Replaying more files or profiling a matching training export
is needed to estimate the effect at that scale.

# Causal memory for empirical tactic retrieval

This extension connects the supplied [conditional memory formalization](CAUSAL_NGRAM_MEMORY.md)
to the [tactic history pilot](PROOF_NGRAM_MEMORY.md) from
[PR 523](https://github.com/nickgou-nuke/info-geometry-lean/pull/523).
The two histories align by supplying the actions strictly before the prediction
to the multi-head reader. The current goal is held fixed.

## Contract

Use a finite type X of distinct observation IDs, a finite context code B
and a finite action code E. Repeated observations have distinct IDs.
For a context map a, a recorded action map f and observation probabilities p,
the table is J = K(a)ᵀ diag(p) K(f). This specialization uses an observed
action as the second deterministic outcome. The stochastic analogue allows
any Markov kernel, including the completed expert router.

1. An injective embedding table permits recovery of the exact recorded
   action set from the multi-head tuple precisely when bucket lookup
   preserves support at every history.
2. A positive cell records an observed key-action pair when each observation
   has positive weight. The exact shortlist budget equals the largest
   row support. Positive row and column scaling preserves that budget.
3. Uniform observation weights turn each cell into the frequency in the
   corresponding context divided by the total number of observations.
   Ranking those cells maximizes in-sample hits at fixed capacity.
4. Independence of either joint table is equivalent to vanishing of every
   two-by-two minor. This also applies with zero cells. Positive diagonal
   scaling preserves the vanishing criterion. With full support it agrees
   with the double-centered log criterion in the supplied patch.

The support criterion requires no logarithm. The rank criterion requires no
cellwise division. Inferring proof validity, held-out performance or hidden
model behavior from these finite results is outside their scope.

## Why the sparse criterion works

Write the joint distribution as $J$, with marginals $m$ and $n$. The theorem
`sum_minors_eq_residual` proves the following identity for every pair of
indices and any stochastic second kernel.

$$
\sum_{k,l}(J_{ij} J_{kl}-J_{il} J_{kj})=J_{ij}-m_i n_j.
$$

The first term sums to $J_{ij}$ because the total mass is one. The second
sums to the product of the two marginals. Therefore vanishing of all minors
implies independence. The converse follows by substituting $J_{ij}=m_i n_j$.
This test works when a marginal is zero. Each minor under positive diagonal
scaling gains the factor $r_i r_k c_j c_l$. The vanishing condition survives,
although the scaled table may need normalization to be a probability law.

The [bridge](../lean/InfoGeometry/LLM/ProofNGramTraffic.lean) specializes
`joint_pos_iff` to deterministic tactic labels and uses `ProofNGram.budget_iff`
and `ProofNGram.empirical_hits_maximal`. The rank criterion uses the two
marginal identities from the geometry patch. Its full-support corollary
uses `interaction_zero_iff_independent`. The support decoder uses exact
equality of label sets for all histories, including unseen histories. It
does not reconstruct counts, arguments to tactics or proofs.

## Reproducing the sparse witness

From the root of a checkout containing the base revision, run

```sh
base=e2aa23c786c63c8992e8936346ed5f7782e4e164
python3 tools/infra/proof_ngram.py benchmark --rev "$base" --index /tmp/heads.json
python3 tools/infra/proof_ngram.py traffic --index /tmp/heads.json -k 3
```

The `traffic` command uses only the two-head rows, so one-head and global
backoff counts cannot duplicate observations. It uses the empirical alphabet
of 67 observed continuation heads among the 77 lexical candidates. All
595 contexts and 67 columns have positive marginals. Of 39,865 possible
cells, 4,385 are positive and 35,480 are zero. The script checks independence
with the exact integer condition $N C_{ij}=C_{i+} C_{+j}$, where $C$ records
counts and $N$ is their total. There is no pseudocount or logarithm.

| Two preceding heads | linarith | rfl |
| --- | ---: | ---: |
| have, have | 113 | 0 |
| apply, intro | 0 | 161 |

The displayed count minor is $18{,}193$. In the entire normalized joint
table this minor is $18{,}193/75{,}846^2$. The theorem
`two_history_dependence` in the [audit](../lean/InfoGeometry/Routing/ProofNGramAudit.lean)
uses exactly the four counts as hypotheses, with arbitrary other cells.
The following check supplies the empirical link separately from kernel
verification.

```sh
python3 - <<'PY'
from pathlib import Path
from tools.infra.proof_ngram import load_index, traffic

revision, split, rows = load_index(Path("/tmp/heads.json"))
assert revision == "e2aa23c786c63c8992e8936346ed5f7782e4e164" and split == "file"
hh, ai = rows["have", "have"], rows["apply", "intro"]
assert (hh["linarith"], hh.get("rfl", 0), ai.get("linarith", 0), ai["rfl"]) == (113, 0, 0, 161)
assert (ai["change"], ai["rw"]) == (1224, 988)
stats = traffic(rows, 3)
assert stats["training_windows"] == 75846 and stats["max_training_hits"] == 45505
assert stats["complete_recall_budget"] == 44 and not stats["independent"]
PY
```

A fixed shortlist of three heads per context covers at most 45,505 of the
75,846 **training** windows. Full empirical recall requires 44 slots at
the widest context. A policy with extra goal features uses a different key,
so the three-slot bound need not apply. The separate held-out experiment
in the [pilot](PROOF_NGRAM_MEMORY.md) measures prediction on unseen files.

The [audit](../lean/InfoGeometry/Routing/ProofNGramAudit.lean) also exhibits
a ranking reversal. After `apply, intro`, the raw count of `change` is 1,224
and that of `rw` is 988. Doubling the `rw` column changes their order. Keep
raw counts for frequency ranking when using diagonal scaling for diagnostics.

## Checks

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.LLM.CausalNGramMemoryAudit InfoGeometry.LLM.ProofNGramTraffic \
  InfoGeometry.Routing.ProofNGramAudit
python3 -m unittest discover -s tests/infra -p test_proof_ngram.py -v
```

The theorem statements quantify over finite types. For an observed log,
use distinct IDs for occurrences and finite codes for contexts and actions.
The discrete witness concerns lexical source windows. It does not measure
expert activation in a trained model or proof success on a live server.

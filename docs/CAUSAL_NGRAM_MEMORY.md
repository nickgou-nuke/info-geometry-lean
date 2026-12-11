# When can a transformer prefetch memory exactly?

An address computed from tokens can be fetched before the hidden state is
ready. The gate and the expert mask can still depend on that state. The main
result, `prefetch_active_experts`, gives an equality of outputs for this
finite real model. It assumes an exact copy of the requested rows.

## Source and scope

The input is the supplied transcript, especially 02:04–02:34 on experts,
04:28–05:53 on n-gram memory, and 07:16–08:08 on prefetch and quantization.
Its SHA-256 is `2d89ca66a819a6d3b324f8f900ddd0559fbc6619a89209eb3f10cfbfe675e982`.
The repository base is `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The reusable declarations live in `InfoGeometry.LLM.CausalNGramMemory`.
Import `InfoGeometry.LLM.NGramRoutingGeometry` for both modules.

We use one additive real-module residual, a shared table and one real gate per
head. A row key may include a head identifier for disjoint tables. The gate
may inspect its own fetched value and the input state. The expert mask may
inspect the updated state. Hashes, gate functions and masks are parameters.
The code makes no claim about a named checkpoint, exact top-k selection,
training, hardware throughput or the correctness of any reported benchmark.
Recurrent attention, speculative decoding and the full model are outside this
contract.

## From tokens to expert outputs

For a token history $s$ ending at the current position, head $h$ hashes the last
$w_h$ tokens in chronological order. A shorter history is used in full.
Write $a_h$ for this address and $D$ for the image of the head set. With
table $T$ and input state $x$, the update satisfies

$$
x+\sum_h g_h(x,T_{a_h})\,T_{a_h}
= x+\sum_{b\in D}\left(\sum_{h:a_h=b} g_h(x,T_b)\right)T_b .
$$

1. `address_at_cut` excludes future tokens and `address_of_suffix` excludes
   any older prefix once the suffix covers every width.
2. `footprint_card_le` and `footprint_full_iff` count unique keys. With
   16 heads the bound is 16. Equality requires distinct addresses.
3. `injectMemory_grouped` proves the displayed identity by partitioning the
   heads. `injectMemory_eq_of_agree` then allows arbitrary cache entries
   outside $D$. `prefetch_active_experts` uses this equality and the cut law
   to replace the masked expert sum by a sum over active experts. Both sides
   retain the shared expert.
4. `decode_iff_constant_on_collisions` concerns a decoder that sees only the
   tuple of fetched values. With an injective table and a nonempty output type,
   it can represent a target exactly iff the target is constant on every fiber
   of the joint address. This places no such restriction on a decoder with
   access to an additional hidden state.
5. `injectMemory_error_le` covers an approximate cache at fixed $x$. If row
   errors are at most $\varepsilon$, original row norms at most $M$, changed
   gate magnitudes at most one and gate changes at most $\delta$, then
   the residual error is at most $|H|(\varepsilon+\delta M)$. The bound
   allows gate drift. It gives no guarantee that a discrete mask stays fixed.

## From routed observations to a contingency table

For finite observations $i$ with masses $p_i$, choose one head and let $a(i)$
be its address. Let $K_{ib}=\mathbf 1_{a(i)=b}$ and let $R$ be a stochastic
kernel from observations to routing outcomes. The construction gives

$$
J=K^\top\operatorname{diag}(p)R,\qquad
J_{be}=\sum_{i:a(i)=b}p_iR_{ie},\qquad
J\mathbf 1=K^\top p,\quad J^\top\mathbf 1=R^\top p.
$$

The repository's mask sets some softmax weights to zero. `completedRouter`
collects the discarded mass at `none`, retaining the original selected
weights at `some e`. The shared expert is outside this distribution.
`ngram_active_traffic` specializes the cell formula to a token suffix,
its gated update and the active mask. `memory_marginal_contraction` gives
an unhalved ℓ¹ bound even if the routing kernels differ.

**Raw address support.** For strictly positive $p$, a positive diagonal scaling
of $K$ with row sums $p$ and column sums $q$ exists exactly when
$q=K^\top p$. Each row has a single allowed position. The row target
therefore fixes the entire scaled row. The converse uses left factor $p$
and right factor $1$. This is a feasibility criterion for this support,
with no iteration or convergence assumption.

**Log interaction.** By `joint_pos_iff`, a cell is positive exactly when
some positive-mass observation has that address and positive probability of
that outcome. Under full coverage, set $L_{be}=\log J_{be}$. Positive
diagonal rescaling preserves

$$
L_{be}-\overline L_{b\cdot}-\overline L_{\cdot e}+\overline L_{\cdot\cdot}.
$$

These bars denote arithmetic averages of logarithms. The marginals above
are sums of probabilities. `interaction_zero_iff_independent` proves that
the full interaction vanishes iff $J=(K^\top p)(R^\top p)^\top$. If a row
or outcome is unreachable, the full-support logarithmic result does not
apply. In particular an always-open mask leaves the auxiliary outcome empty.

## Repository matches

| Existing Lean module under InfoGeometry | Declaration used | Purpose |
|---|---|---|
| Canonical.MixtureOfExperts | MoE.MoELayer | Expert maps on the hidden state |
| LLM.CliffordCantorGraphRouting | SparseMask, maskedRoutingWeight, routingSoftmaxWeight_sum_one | Select experts and account for discarded mass |
| Canonical.DeltaKernelIdentity | deltaKernel | One-hot address matrix |
| Epistemology.VariationalRG | ProbDist, MarkovKernel, pushforward, markov_tv_contraction | Finite probability and contraction |
| Probability.BipartiteLogCoupling | diagonal_core_is_peak_sum, triFactor_row_marginal, triFactor_col_marginal, log_scaling_invariant, log_product_zero | Joint traffic and log invariance |
| Probability.AitchisonContingency | interaction_apply | Explicit mean-of-logs coordinates |
| Spectrometry.TableBalancing | diagonalScale, rowSum, colSum, logInteraction_zero_iff_rank_one, balanced_rank_one_unique | Feasibility and factorization by actual marginals |
| Spectrometry.MatrixLogCentering | interaction_apply_eq_doubleCenter | Matrix and entrywise centering agree |

The separate `LLM.TrialityMoE` and `LLM.Llama4PythonBlockSpec` modules also
have shared and routed paths. The proof uses the graph router directly and
does not identify its weights with the sigmoid selection in the latter module.
The existing `InfoGeometryLLM` submodule glob covers the added files.

## Regression checks

The audit proves six cases. They cover two suffix widths and a short history,
two heads sharing one row, lost first-token information, all experts masked,
an unreachable bucket and a dependent table with uniform marginals. The last
case has diagonal entries $3/8$ and off-diagonal entries $1/8$. Independence
would require every entry to equal $1/4$.

With the pinned repository dependencies available, run the following from
the checkout root. The target imports the two modules and prints the axiom
dependencies of all new definitions and theorems.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.LLM.CausalNGramMemoryAudit
```

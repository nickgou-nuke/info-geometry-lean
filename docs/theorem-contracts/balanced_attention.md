# Balanced attention, measurement and alignment

The December 2026 balanced-attention proposal starts from the rectangular
[transport construction](../TRACE_WEIGHTED_RECTANGULAR_SINKHORN.md). Its Lean
entry point is [BalancedAttention](../../lean/InfoGeometry/LLM/BalancedAttention.lean)
in the namespace `InfoGeometry.BalancedAttention`. The six source modules adapt
the supplied draft for the repository at `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
The original KL equality criterion and the standard dependency pins are retained.

## Which matrix is being normalized?

For a joint table $P$ with positive row masses $a$ and column masses $b$,
conditioning on the query gives $W_{ij}=P_{ij}/a_i$. Each row sums to one.
Conditioning on the input column instead gives $R_{ij}=P_{ij}/b_j$.
Each column sums to one and $Rb=a$. With $n$ tokens and uniform probability
marginals, $W=R=nP$ is doubly stochastic. With unit marginals the coupling
itself is doubly stochastic and has total mass $n$.

For a real cost $C$ and positive temperature $\varepsilon$, let
$K_{ij}=\exp(-C_{ij}/\varepsilon)$ and let $Q_{ij}=u_iK_{ij}v_j$ for strictly
positive factors. For every nonnegative $P$ with the same two marginals as $Q$,

$$
F_\varepsilon(P)-F_\varepsilon(Q)=\varepsilon D(P\Vert Q),\qquad
F_\varepsilon(P)=\sum_{ij}\big(C_{ij}P_{ij}+\varepsilon P_{ij}\log P_{ij}\big).
$$

The generalized divergence has summand $x\log(x/y)-x+y$. Its two mass
terms matter when comparing a plan to the unbalanced reference $K$.
The proof combines the KL Pythagorean identity with equality of total mass.
Zeros in $P$ are allowed. For the dense convergence result both index types
are finite and nonempty, and the prescribed positive marginals have equal total.

## Source map

| Module | Contract |
| --- | --- |
| [EntropicAttention](../../lean/InfoGeometry/LLM/EntropicAttention.lean) | Uses the thermodynamic Gibbs kernel and scaling potentials. `freeEnergy_gap` measures the exact defect. `freeEnergy_minimal` characterizes equality. `conditional_transport` gives the input-column convention. |
| [LogDomainAttention](../../lean/InfoGeometry/LLM/LogDomainAttention.lean) | `logSinkhornPlan_eq_logIterate` identifies the exponential of the spectral full log plan at index $k$ with the transport iteration at $k+1$. A completed sweep ends with column normalization. Positive-temperature convergence is for plans. |
| [KrausAttentionReadout](../../lean/InfoGeometry/LLM/KrausAttentionReadout.lean) | For real $K_r$, measuring $\sum_r K_r \operatorname{diag}(p) K_r^\top$ gives $Tp$ where $T_{ij}=\sum_r (K_r)_{ij}^2$. If both completeness sums equal the identity, one distribution on permutations works for every $p$. |
| [AlignmentPolytope](../../lean/InfoGeometry/LLM/AlignmentPolytope.lean) | A supplied readout from finite derivations to permutations gives a restricted convex hull. Membership corresponds to mixing derivations, even when some have the same readout. Extreme points recover the permitted alignments and hull inclusion detects inclusion of the generating sets. |
| [EntropySelection](../../lean/InfoGeometry/LLM/EntropySelection.lean) | On a compact set in a Hausdorff space with continuous cost and penalty, every cluster point of exact minimizers as $\varepsilon_k>0$ tends to zero minimizes the penalty among cost minimizers. Uniqueness gives convergence. |
| [BalancedAttention](../../lean/InfoGeometry/LLM/BalancedAttention.lean) | A positive bistochastic Kraus readout is recovered with $C=-\varepsilon\log T$. Every nonempty alignment hull admits a minimizer. Strict convexity of the sum of $x\log x$ on nonnegative tables gives maximum-entropy selection. A tied two-token problem stays fractional. |

## What a mask misses

The three cyclic shifts cover every edge between three input and output
positions. Every mixture has a constant diagonal because each shift fixes
all positions or none. The positive doubly stochastic table

$$
T=\frac1{12}\begin{pmatrix}1&10&1\\10&1&1\\1&1&10\end{pmatrix}
$$

has $T_{33}-T_{11}=3/4$ in one-based indexing. The Lean example
`cyclicObstruction_spec` uses positions 2 and 0. At cost $-\log T$ and
temperature one the unrestricted Gibbs kernel already has both unit
marginals. A mask keeping all permitted edges therefore admits this
excluded coupling. A parser must supply the permitted readouts separately.

The permutation formula describes a diagonal measurement. Off-diagonal
coherences can survive the original Kraus action. No mixed-unitary converse
is assumed. The annealing result requires exact minimizers at each temperature.
It provides no schedule for truncating the inner Sinkhorn loop.

## Reproduction

Run the following commands from a provisioned checkout. The first command
uses only the Python standard library. The last command checks transitive
axioms for declarations from the six modules and their four transport owners.

```sh
python3 tools/python/balanced_attention_examples.py
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Physics.TransportBirkhoff InfoGeometry.LLM.BalancedAttention
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.LLM.BalancedAttentionAudit
```

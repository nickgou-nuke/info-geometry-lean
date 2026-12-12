# What two V4.1 Engram reads determine

**At either layer of the Flash layout, 15 specified row indices from two
consecutive positions determine the five compressed input IDs.** We give a
decoder and a proof of uniqueness under residue errors. A separate theorem
characterizes which raw-history targets admit any decoder. vLLM uses direct
embedding lookup and learned fusion. The inverse here is an external diagnostic.

This extends [the demo analysis](ENGRAM.md), originally developed on
[PR 523](https://github.com/nickgou-nuke/info-geometry-lean/pull/523)
at `341d4c65fa856074a1add25e72e8805ea6790975`. The namespace is
`InfoGeometry.LLM.Engram.V41`. All new owners enter via
[EngramV41Audit.lean](../lean/InfoGeometry/LLM/EngramV41Audit.lean).

## Evidence and conventions

* [Flash configuration](https://huggingface.co/deepseek-ai/DeepSeek-V4.1-Flash/raw/main/config.json)
  supplies layers 1 and 14, 99,092 compressed IDs, orders 2 through 4,
  eight heads per order, width 256 and base table size 16,000,000.
  The two table totals are 384,006,168 and 384,016,682 rows.
* [vLLM at c9f30c6](https://github.com/vllm-project/vllm/blob/c9f30c6ebcc0d7313ac5d364153de3fcac7c5936/vllm/models/deepseek_v41/common/engram.py#L182-L255)
  supplies the odd multipliers, distinct primes and cumulative offsets.
  [The kernel](https://github.com/vllm-project/vllm/blob/c9f30c6ebcc0d7313ac5d364153de3fcac7c5936/vllm/models/deepseek_v41/common/engram.py#L324-L375)
  updates one rolling word per order **before** taking eight remainders.
  We use that implementation wherever the overview suggests independent hashes.
  The Python test regenerates the constants and compares them with the Lean literals.
  Lean checks bounds and coprimality on those literals. RNG equivalence is external.
* Each observation includes layer, position, order and head identity.
  Subtract the known offset of each head to get its local row.
  `global_eq_iff` proves that adding fixed offsets preserves distinguishability.
  The two positions belong to one layer and request, with all lookbacks
  known. There is no dead token, masked span or synthetic padding among
  those five IDs. The kernel may replace unavailable or blocked history by padding.
* The [public demo](https://github.com/deepseek-ai/Engram/blob/fb7f84a21f91223715394a33a1dc24bbfb7f788e/engram_demo_v1.py)
  has orders 2 and 3, layers 1 and 15, and smaller primes. Its earlier
  four-residue proof and four-ID decoder are separate results.

## From fibers to a decoder

[EngramResidueCode.lean](../lean/InfoGeometry/LLM/EngramResidueCode.lean)
uses arbitrary dependent observations. In `joint_iff_singleton`, injectivity
is equivalent to the intersection of the fibers over every attainable
observation being a singleton. Restrict the domain to admissible states to
model a prior. A non-injective map may still have some singleton fibers.
`delay_two_iff` states exactly when a further observation separates all
previously aliased pairs. For a nonempty output type, `target_decoder_iff`
says a target factors through the observation precisely when it is constant
on each joint fiber. This last equivalence carries no computation bound.

Fix a position and order. For a mixed word $0\le m<2^{63}$, the local rows
are $r_i=m\bmod p_i$. The layout has pairwise coprime moduli within each
band and $p_i\ge 16{,}000{,}000$. Three moduli have product exceeding
$2^{63}$. Mathlib's `Nat.chineseRemainderOfList` recovers the unique bounded
word from **any three** correct coordinates (`decodeThree_eq`).
This is a deterministic argument. Independent collision probabilities play no role.

Two different bounded words therefore agree in at most two coordinates.
Their Hamming distance is at least six. Zero and $p_0p_1$ attain six
(`distance_lower`, `distance_sharp`). With $e$ unknown wrong residues
and $s$ known erasures per eight-head band, uniqueness follows when
$2e+s<6$ (`unique_word`, `robust_trace`). The unit of error is a single
integer residue. The result also holds for adversarial choices of locations.
Five erasures, two errors, or two errors and one erasure are covered.

For layer 1 bigrams the report $(0,0,48,720,2688,0,0,0)$ is three errors
from both zero and 256002176004503 (`midpoint`). This shows the limit on
the full 63-bit interval. Attaining these words with actual tokens would
require a further argument. The Python decoder enumerates at most 56 live
triples per band, filters by range and disagreement count, and rejects
nonunique results. Lean proves uniqueness under the stated budget.

## Why overlap helps

[EngramOverlap.lean](../lean/InfoGeometry/LLM/EngramOverlap.lean)
reuses `Mixer.sampled_fits`, `Mixer.word_lt` and `Mixer.product_lt` from
[EngramAddress.lean](../lean/InfoGeometry/LLM/EngramAddress.lean).
They ensure natural-number XOR agrees with nonnegative signed 64-bit
arithmetic on these inputs. Write $x_0$ for the newest ID through $x_4$
for the oldest. Let $a,b,c,d$ be the positive multipliers in lookback order.
For adjacent positions $j=0,1$ the three recovered words are

$$
U_j=(a x_j)\oplus(b x_{j+1}),\quad
V_j=U_j\oplus(c x_{j+2}),\quad
W_j=V_j\oplus(d x_{j+3}).
$$

XOR cancellation and exact division give

$$
x_4=(V_1\oplus W_1)/d,\quad x_3=(U_1\oplus V_1)/c,\quad
x_2=(U_0\oplus V_0)/c,
$$

$$
x_1=(U_1\oplus(b x_2))/a,\qquad x_0=(U_0\oplus(b x_1))/a.
$$

The later $W_0$ provides a check on $x_3$. The Lean inverse uses only
heads 0, 1 and 2 of the five words above. `fifteen_suffice` allows all
other coordinates to be arbitrary. This is a sufficient count, with no
minimality claim. `recoverFive_eq` and `joint_fiber` prove the inverse
and singleton intersection. `single_position_loses` changes the unseen
endpoint for either individual position. Even all eight four-gram heads
alone factor through one word and $99092^4>2^{63}$
(`fourgram_alone_loses`). This argument leaves open whether all 24 heads
at one position separate the four IDs visible at that position.

| Question | Exact scope |
| --- | --- |
| Can a raw-history target be decoded from the two observations? | `raw_target_iff` requires and suffices that equal compressed histories give equal targets. Token normalization can identify distinct inputs permanently. |
| Can fetched vectors recover the same information? | Apply `target_decoder_iff` to the actual observation after table lookup. A constant table erases all index differences. The weights supply no injectivity hypothesis here. |
| Can a smaller proof candidate budget preserve full log recall? | `proof_budget_iff` applies [ProofNGram.budget_iff](../lean/InfoGeometry/Routing/ProofNGram.lean). With the same five preceding compressed actions, the sharp budget is the largest number of distinct observed labels for one history. Re-encoding cannot resolve ambiguity within such a history. |
| Can the hidden state resolve a collision? | It can supply additional evidence. Equal inputs to a deterministic gate yield equal outputs. No guarantee of knowledge recovery, improved ranking or proof completion follows. |

## Distributed lookup and the gate

[EngramDP.lean](../lean/InfoGeometry/LLM/EngramDP.lean) models the
[TP-major rank assignment](https://github.com/vllm-project/vllm/blob/c9f30c6ebcc0d7313ac5d364153de3fcac7c5936/vllm/models/deepseek_v41/common/engram.py#L696-L741),
[standard lookup](https://github.com/vllm-project/vllm/blob/c9f30c6ebcc0d7313ac5d364153de3fcac7c5936/vllm/models/deepseek_v41/common/engram.py#L1364-L1380)
and [rank-major row selection](https://github.com/vllm-project/vllm/blob/c9f30c6ebcc0d7313ac5d364153de3fcac7c5936/vllm/models/deepseek_v41/common/engram.py#L1475-L1539).
One unit is a whole head vector. Let $H$ count heads, $T$ tensor ranks,
$D$ effective Engram data ranks and $L$ the padded token count per replica.
For positive $T,D$ set $W=\lceil H/(TD)\rceil$. Check
$(TD-1)W<H\le TDW$ so no shard is empty.
For head $h$ let $q=\lfloor h/W\rfloor$. The TP owner is
$\lfloor q/D\rfloor$, and the DP owner is $q\bmod D$.
The source vector for token $i$ of replica $r$ is

$$
((q\bmod D)DL+rL+i)W+(h\bmod W).
$$

`owner_lt` and `sourceIndex_lt` bound those indices. `select_staged`
inverts the flattening. `live_row` proves equality to direct lookup for
any payload type on valid tokens, assuming the specified rank-major
buffer. Discarded cells are modeled as `none`, without prescribing the
bytes used as padding. For TP 2 and DP 4, 24 heads give three per shard.
With counts $(7,0,5,1)$, replica 2, token 4 and head 23 use tensor rank
1, vector 308. `ragged_example` checks this case, a tail case and an
invalid seven-shard layout.

The [topology options](https://docs.vllm.ai/en/latest/features/engram/#data-parallel-topologies-deepseek-v41)
change storage and communication.

| Path | Storage and exchange | Proof scope |
| --- | --- | --- |
| Replicated TP shards | One logical copy per DP replica, local lookups | Effective $D=1$ for indexing |
| Eligible shared CPU memory | One host copy per node, each replica prefetches its own tokens. This can be enabled by default. | Effective $D=1$, excludes registration and synchronization |
| Standard head sharding across DP | Gather padded requests, look up local heads, gather rows, select replica, concatenate TP and trim | `live_row` with actual group size $D$ |
| Peer row access | Some GPU configurations read remotely owned rows directly | Outside this collective proof |

Token IDs and their lookbacks suffice to calculate addresses before fusion.
Overlap with compute depends on scheduling and bandwidth. The theorem
presumes correct payload transport. It makes no claim about CUDA,
collective progress, performance or repair of missing embedding vectors.

The [Triton gate](https://github.com/vllm-project/vllm/blob/c9f30c6ebcc0d7313ac5d364153de3fcac7c5936/vllm/models/deepseek_v41/common/engram.py#L1445-L1472)
uses the negative square root only for negative scores. In real arithmetic
the active gate equals the [demo gate](../lean/InfoGeometry/LLM/EngramFusion.lean)
off zero. At zero it gives $\sigma(0.001)>1/2$ for the $10^{-6}$ clamp.
`residual_eq_iff` proves exact pass-through iff the position is inactive
or its projected value is zero. Floating-point rounding and underflow are
outside that statement. The demo convolution is absent from this residual.

## Replay

Run sequentially from a configured repository with its pinned dependencies.
The experiment uses NumPy 2.3.5 and synthetic IDs. No model weights are needed.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.LLM.EngramV41Audit
python3 -m unittest discover -s tests/infra -p 'test_engram_v41.py' -v
python3 tools/infra/engram_v41.py > /tmp/EngramV41.json
```

The [CPU experiment](../tools/infra/engram_v41.py) recovers the chronological
sequence $[99091,31,0,501,893]$ before and after two errors and one erasure in
**every** band. It compares 312 live payloads in each layer with direct
lookup using virtual table values, then exercises a padded final head.
The table estimates use one byte per scale per 32 channels, with 256
FP8 bytes or 128 packed MXFP4 bytes per row before scales. Across both
layers this gives 202,758,032,400 or 104,451,107,600 bytes per copy.
These are conditional payload sizes, excluding allocators, buffers,
other weights and replicas. The experiment reads neither a weight file
nor a running server.

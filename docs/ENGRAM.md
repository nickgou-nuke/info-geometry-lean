# What survives Engram lookup?

In the [official demo](https://github.com/deepseek-ai/Engram/blob/fb7f84a21f91223715394a33a1dc24bbfb7f788e/engram_demo_v1.py),
each order uses one shared XOR word. Four of its eight residues already
determine this word on the valid input range. A single position can still
confuse two histories. Reading the addresses of **two successive positions**
recovers four compressed IDs exactly.

The original experiment used [PR 523](https://github.com/nickgou-nuke/info-geometry-lean/pull/523)
at `341d4c65fa856074a1add25e72e8805ea6790975`. It uses the existing
[causal reader](../lean/InfoGeometry/LLM/CausalNGramMemory.lean) and
[proof-log support](../lean/InfoGeometry/Routing/ProofNGram.lean).
The new imports are one-way. The standalone audit is the build target.

## Address theorem

[EngramAddress.lean](../lean/InfoGeometry/LLM/EngramAddress.lean) works in
`InfoGeometry.LLM.Engram`. Fix one layer. Let x, y and z be the current,
previous and oldest compressed IDs, with missing positions replaced by
the compressed padding ID. For shared multipliers a, b and c define

$$
U_t=(a x)\mathbin{\mathrm{XOR}}(b y),\qquad
V_t=U_t\mathbin{\mathrm{XOR}}(c z).
$$

The demo takes residues of U for bigrams and V for trigrams. Tagging each
residue with its head models disjoint embedding blocks. This leaves sixteen
distinct reads at one position, regardless of local row numbers.

| Demo operation | Lean result | Assumptions and scope |
| --- | --- | --- |
| Compressed IDs and odd multipliers | `Mixer.sampled_fits`, `Mixer.word_lt` | Valid IDs below vocabulary size at most $2^{63}$ and samples within the demo's integer range. Products and XOR remain below $2^{63}$. |
| Prime heads | `demo_covers`, `recover_eq`, `three_insufficient` | The first four moduli of each of the four groups are pairwise coprime and their product covers the interval. Zero and the product of the first three coincide at those three heads. This witness is in the word domain. |
| Tagged table lookups | `address_apply`, `distinct_reads`, `before_action` | Zero-based proof decisions exclude the next action. The demo includes the current input. Use the last observed action as that input. |
| One position | `unpack_eq`, `address_eq_iff` | With positive c and bounded products, two full tuples coincide exactly when $(U_t,z)$ coincides. |
| Two adjacent positions | `readFour_eq` | Also require positive a. Both positions must use the same layer and the same compression. |
| Decoding and proof traffic | `decode_iff`, `matching_rows`, `support_eq` | An unrestricted decoder on injective table reads exists exactly for targets constant on these fibers. The signature and address select identical logged row IDs even without an embedding assumption. |

Mathlib's `Nat.chineseRemainderOfList` gives an explicit recovery algorithm.
For layer 1 bigrams, the product grows from 270101849708973493 to
174600047994423772265539 on adding head four. Heads five through eight
can supply additional learned features even though their row indices are
determined by the first four.

After recovery of U and V, XOR cancellation gives
$z=(U_t\mathbin{\mathrm{XOR}}V_t)/c$.
Apply this twice to get $x_{t-2}$ and $x_{t-3}$. Then compute

$$
x_{t-1}=(U_{t-1}\mathbin{\mathrm{XOR}}(b x_{t-2}))/a,\qquad
x_t=(U_t\mathbin{\mathrm{XOR}}(b x_{t-1}))/a.
$$

Both divisions are exact. The decoder acts on tagged addresses before
embedding. Identical compression codes remain indistinguishable. A real pad
and an inserted pad can coincide. At a single position, the chronological
triples (7, 0, 3) and (7, 1, 0) already agree at both words for multipliers
(1, 3, 5). No further modulus splits this pair. This is a counterexample
for admissible parameters. It makes no claim about a trained checkpoint.

## Fusion and the sharp token window

[EngramFusion.lean](../lean/InfoGeometry/LLM/EngramFusion.lean) uses a
whole concatenated embedding followed by key and value projections.
The earlier `injectMemory` sums gated heads and has a different formula.
`Stream.affine` constructs the real affine projections on finite coordinates.
The model describes one stream at a time. Across streams keep the same
value projection and vary the query, key, gains and channel weights.

For a scaled dot product s of RMS-normalized key and query, the gate is

$$
g(s)=\sigma\left(\sqrt{\max(|s|,10^{-6})}\,\operatorname{sign}(s)\right).
$$

Theorems `gate_bounds`, `gate_neg` and `gate_discontinuous` give strict
bounds, $g(-s)=1-g(s)$ and a jump at zero. The value at zero is one half.
For $0<s\le 10^{-6}$ the value is $\sigma(0.001)$. A uniform Lipschitz
estimate for this gate would fail.

The depthwise convolution uses lags 0, 3, 6 and 9 in reversed kernel
order, skipping missing taps after normalization. The output includes the
backbone residual, gated value and SiLU of the convolution. `Stream.prefetch`
proves invariance to a changed future and to table changes outside the
four valid footprints, with matching hidden inputs through the cut.
`Stream.output_of_signatures` needs matching queries and static signatures
at the valid taps. It works for arbitrary deterministic table values.

At the same time index with those four queries fixed, the last twelve
tokens suffice by `Stream.twelve_tokens`. The one-channel witness
`Audit.eleven_insufficient` changes only token zero at time eleven. Both
hidden streams are identically zero. The output changes through the
lag-nine trigram. This bound concerns the direct memory path only.
The queries can carry information from arbitrarily far back.

## Finite proof-head experiment

The [census](../tools/infra/engram_census.py) sorts the PR's 77 tactic
heads alphabetically and regenerates odd multipliers for that local vocabulary
with NumPy 2.3.5, seed zero and layer IDs 1 and 15. It keeps the demo's 32
prime sizes. The enumeration uses full chronological words with no padding.
For h heads it groups residues by their product modulus. For h at least four
the original word is an equivalent key. The joint columns take h heads
**per order**. Each entry counts unordered pairs of different words mapping
to a common key.

| Layer | Domain | One head | Two heads | Three heads | Four to eight heads |
| --- | --- | ---: | ---: | ---: | ---: |
| 1 | 5,929 bigrams | 27 | 0 | 0 | 0 |
| 15 | 5,929 bigrams | 26 | 0 | 0 | 0 |
| 1 | 456,533 trigrams | 161,137 | 0 | 0 | 0 |
| 15 | 456,533 trigrams | 161,863 | 1 | 0 | 0 |
| 1 | 456,533 trigrams, both orders | 22 | 0 | 0 | 0 |
| 15 | 456,533 trigrams, both orders | 33 | 0 | 0 | 0 |

The layer-15 two-head trigram collision is between
`nlinarith, omega, split` and `suffices, subst, use`. A third trigram
head separates them, as does the first bigram head.
[EngramAudit.lean](../lean/InfoGeometry/LLM/EngramAudit.lean) checks the
specific arithmetic. The census and the mapping from names to IDs are
external computations.

For the PR file split, 75,846 training windows occupy 595 bigram histories.
At layer 1 the first head merges `dsimp, congr` and `unfold, refine` in
row 325383. Their separate best three-label lists hit 19 and 132 observations.
Pooling yields 136, a loss of 15. The global optimum drops from 45,505 to
45,490. Two heads restore 45,505. At layer 15 one head already keeps the
same training optimum but changes support at three unobserved queries.
For both layers the widest occupied history still requires 44 labels.

An exact retrieval index can retain full keys and recheck them **before**
truncation, as proved by `ProofNGram.bucket_recheck_rows`. Additional residues
cannot split genuinely different labels attached to one history. Testing
pre-action goal features is a separate experiment. Neither held-out recall
nor proof completion, latency, model training or floating-point conformance
follows from this census.

## Reproduction

In a configured checkout with the PR base, run the following sequentially.
The optional numerical experiment needs NumPy. The Lean source uses the
existing Lean 4.34.1 and Mathlib pins.

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.LLM.EngramAudit
python3 tools/infra/run_locked_lean.py --exclusive-lock lean/InfoGeometry/LLM/EngramAudit.lean -DwarningAsError=true
python3 -m unittest discover -s tests/infra -p test_engram_census.py -v
base=e2aa23c786c63c8992e8936346ed5f7782e4e164
python3 tools/infra/proof_ngram.py benchmark --rev "$base" --index /tmp/engram-heads.json
python3 tools/infra/engram_census.py --index /tmp/engram-heads.json > /tmp/engram-census.json
```

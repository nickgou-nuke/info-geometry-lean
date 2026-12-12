# Correcting bit errors in Engram addresses

The decoder protects the *index* of a stored or transmitted memory read.
The head, layer, order, position, table layout and offset must be known.
The scheme is an optional addition to [the V4.1 address model](ENGRAM_V41.md).
It changes the wire format. No change to a deployed vLLM runtime is assumed.

**One band encodes a bounded mixed word into 384 bits. It corrects any
23 flipped bits and flags exactly 24.** All six modeled combinations of
layer and order have a pair of bounded words at distance 48. A decoder
with no extra information cannot guarantee correction of 24 flips on this
domain. Token reachability of the extremal pairs is a separate question.

## Choosing a decoder

| Input | Bits per unit | Guarantee |
| --- | ---: | --- |
| One extended binary Golay block | 12 → 24 | Correct 0–3 flips. Reject exactly 4. A five-bit pattern can decode to a different message. |
| Local row below its head modulus | 24 → 48 | Correct through three flips in **each** half, including 3+3. A single four-flip half forces an erasure. |
| Eight local rows of one order | 192 → 384 | With the full-distance decoder, correct any 23 flips across the band, regardless of concentration. Reject exactly 24. |
| Two unmasked positions, three orders each | 1,152 → 2,304 | Recover all five compressed IDs whenever **each** of the six bands has at most 23 flips. |

Six protected bands occupy 288 packed bytes, compared with 144 bytes for
the 48 packed local indices. Python integer objects have additional overhead.
This comparison excludes the embedding vectors and external tags. If all
16 blocks are each lightly damaged, separate block decoding
can succeed above the 23-bit total. The full-distance decoder deliberately
requires its own radius test. The two criteria are distinct.

## Why the bound holds

1. The existing polynomial encoder uses the low bit as the constant term.
   Multiply the 12-bit polynomial by $g=1+X^2+X^4+X^5+X^6+X^{10}+X^{11}$
   (0xC75) over $\mathbb F_2$, then append even parity at bit 23.
   The existing minimum-weight proof derives order 23 for a root of the
   generator and applies the Frobenius lemmas to four consecutive roots.
   A Vandermonde system on the nonzero support rules out cyclic weight at
   most four. Double evenness then gives extended weight at least eight.
   This decoder uses that result directly.
2. Any three correct head residues determine the 63-bit word by the
   Chinese remainder theorem. Distinct words differ on at least six heads.
   Each differing local index changes at least one Golay block and therefore
   at least eight bits. The combined distance is at least $6\cdot8=48$.
3. At most five packets can have four or more flips if the total is 23.
   At least three decoded rows are correct. Enumerate surviving triples,
   deduplicate bounded CRT solutions and **re-encode** each candidate. Use
   all 384 raw received bits, including flagged packets, when measuring
   distance. The true candidate occurs and two candidates within 23 would
   be at most 46 apart. The Python code tries at most 56 unordered triples.
   Lean permits ordered triples and deduplicates their results.
4. At 24 flips, the true word is outside the acceptance radius. Any other
   accepted candidate would be at most 47 bits from it. The midpoint
   certificates exhibit actual ambiguous observations for all six bands.
   For layer 1 bigrams, use 6650463859007955029 and 6650719863231969852.
   Take heads 0–3 from the first word and 4–7 from the second. The result
   is 24 flips from either. Moving one more bit toward the second can
   cause a wrong decision if the first was sent.
5. The earlier overlapping inverse now consumes six corrected bands.
   For the current and previous mixed words, XOR of successive orders
   isolates the older IDs. The recovered middle ID resolves the two
   adjacent bigrams. Both positions must belong to one uninterrupted
   request with all five lookbacks available as compressed IDs.

## Lean source map

| File | Main result |
| --- | --- |
| [BinaryGolayRootField](../lean/InfoGeometry/Combinatorics/BinaryGolayRootField.lean) | `exists_generator_root`, `exists_generator_root_order_twenty_three` |
| [ExtendedBinaryGolay](../lean/InfoGeometry/Combinatorics/ExtendedBinaryGolay.lean) | `minimumWeight_encode_finite`, `minimumWeight_eq_eight_finite` |
| [GolayDecoder](../lean/InfoGeometry/Combinatorics/GolayDecoder.lean) | `accepted_iff`, `reject_four`, `short_error_unique`, `number_bits`, `unpack_correct` |
| [GolayLeechDecoder](../lean/InfoGeometry/Canonical/GolayLeechDecoder.lean) | `scaled_distance`, `closest_class`, `attains_minimum`, `accepts_iff_near` |
| [EngramGolay](../lean/InfoGeometry/LLM/EngramGolay.lean) | `separation`, `mem_viable`, `receive_correct`, `reject_24`, `readFive_correct` |
| [EngramGolayRadius](../lean/InfoGeometry/LLM/EngramGolayRadius.lean) | `midpoint_cost`, `separation_sharp`, `no_uniform_radius_24` |
| [EngramGolayAudit](../lean/InfoGeometry/LLM/EngramGolayAudit.lean) | First basis word, error boundaries, lattice tie, axioms of the seven modules |

## Geometry of the hard-decision input

The [Golay coordinate construction](https://arxiv.org/pdf/1712.07986#page=24)
uses integer numerators and scale $1/\sqrt8$. The repository's even branch
has $2c+4z$ with even coordinate sum of $z$. Its odd branch has $1+2c+4z$
with odd coordinate sum of $z$. Here $c$ is a lifted codeword. For a hard
binary observation $r$, lift it to $2r$, which may lie outside the lattice.

$$
\left\|\frac{2c-2r}{\sqrt8}\right\|^2=\frac{d_H(c,r)}{2}.
$$

Changing an even representative by multiples of four leaves an integral
gap of at least two in every mismatched coordinate. Odd points incur an
integral gap of at least one in each of 24 coordinates. At up to three
errors the sent lift scores at most 12 before division by eight. Every
minimizer projects to the sent codeword. A minimizer exists because the
canonical lift attains the bound. For two flipped bits of the zero word,
the origin and the numerator $(4,4,0,\ldots,0)$ tie. Both decode to zero.
This establishes the result for the existing numerator carrier and hard
observations. Arbitrary continuous noise and lattice classification are
outside the theorem.

## CPU example

Run from a configured checkout with NumPy for the V4.1 experiment.

```python
from tools.infra.engram_golay import protect_history, recover_history

ids = [99091, 31, 0, 501, 893]  # chronological compressed IDs
bands = protect_history(1, ids)
masks = [0x75] * 4 + [7, 0, 0, 0]
noisy = [[v ^ e for v, e in zip(b, masks)] for b in bands]
assert recover_history(1, noisy) == ids
noisy[0][7] ^= 1
assert recover_history(1, noisy) is None
```

The [CPU codec](../tools/infra/engram_golay.py) uses a syndrome table of
2,325 leaders out of 4,096 slots. Its low 11 syndrome bits are the
polynomial remainder and its high bit is parity. The Lean reference decoder
searches the finite ball. [Regression tests](../tests/infra/test_engram_golay.py)
check all messages against the coefficient formula, all masks of weight
zero through four on three messages, and both sides of the 23/24 boundary.
Python additionally checks the consistency of the reconstructed windows.
The Lean theorem covers the specified corruption budget. Equivalence of
the Python implementation and compiled Lean as programs remains unproved.

Use the codec only when address storage or transport needs protection.
It cannot repair a collision before encoding, wrong head tags, damage to
table contents, or a corrupted source token. There is no assertion of a
latency or accuracy gain. The reference implementation does no GPU work.

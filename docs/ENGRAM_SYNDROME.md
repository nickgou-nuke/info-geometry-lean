# Systematic Golay slots and continuous Leech decoding for Engram

Choose the receiver by what the sender encoded. A hard address has twelve
information bits per protected block. A real address uses a specified point
in a 24-dimensional codebook. The results apply to a stored or transmitted
index with known head, table size and offset. They cannot reverse an
earlier tokenizer collision or recover arbitrary embedding values.

| Received signal | Receiver | Acceptance guarantee |
| --- | --- | --- |
| 23 bits after puncturing | `decode23` | Every observation has a unique center within three flips. There is no spare syndrome to report a failure. |
| 24 systematic bits | `decode` | Correct through three flips. Reject exactly four. |
| 24 polynomial-format bits | `decode_legacy` | Same codebook and same acceptance rule, with the original message labels. |
| 48-bit protected row | `decode_row` | Correct up to three flips in each block. A decoded index must also fit the head. |
| 24 real coordinates | `decode_leech` | Return a lattice numerator only if the squared error in physical units is strictly less than one. |
| 24 real coordinates for a systematic slot | `decode_real_slot` | Apply the same radius test and require a canonical binary lift. Return the twelve information bits. |

All functions above are in `tools/infra/engram_systematic.py`. The module
requires only the Python standard library and the preceding `engram_golay.py`.
It has no model or GPU dependency. The full-address CRT decoder in
`engram_golay.py` retains its polynomial wire format.

## 1. Keep the codebook and change the labels

The existing low-first binary encoder multiplies polynomial coefficients
by $g=$ `0xC75` and appends even parity. The first twelve bits equal
$m g \bmod X^{12}$. The inverse of $g$ modulo $X^{12}$ is `0xF25`.
For systematic payload $u$, encode $m=u g^{-1}\bmod X^{12}$.
Lean checks the low block on the twelve basis rows and extends the result
by linearity. The change is bijective. In particular, polynomial message
1 and systematic message `0xC75` both encode as `0x800C75`.
Systematic message 1 encodes as `0xC75001`.

In row notation, $G=[I_{12}\mid P]$, $c=uG$ and $s=rG^T$.
The column convention in Lean computes the same bits by $Gr^T$.
Self-duality makes $G$ a parity-check matrix. Orthogonality gives
$PP^T=I_{12}$ in characteristic two. For $r=(a,b)$ the syndrome is
$a+bP^T$. A syndrome number depends on the basis of checks, so the
earlier polynomial remainder table and this table have distinct indices.

## 2. Detection and correction answer different questions

For $r=c+e$, the syndrome equals that of $e$. A nonzero error of
weight at most seven cannot itself be a codeword. Detection mode rejects
any nonzero syndrome. Correction mode subtracts a matching low-weight
leader, even if it was a different error that produced the syndrome.

| Actual bit flips | Detection mode | Radius-three correction mode |
| --- | --- | --- |
| 0 | Clean | Correct |
| 1–3 | Flag | Correct |
| 4 | Flag | Erasure, six nearest words |
| 5 | Flag | Always a wrong decision |
| 6 | Flag | Erasure or a wrong decision |
| 7 | Flag | Always a wrong decision |
| 8 | A nonzero octad can be invisible | No universal guarantee |

Every extended word is within four flips of the code by punctured
perfectness. An odd-weight disturbance is an odd distance from every
codeword, so its nearest distance is one or three. For five or seven
errors that nearest word must differ from the transmitted word.
The correction guarantee concerns a single block. Additional integrity
information or the outer residue decoder can change the final decision.

### Why four flips give a six-way tie

There are $1+24+276+2024=2325$ syndromes with a unique error of weight
at most three. The remaining $4096-2325=1771$ each have at most six
weight-four leaders. Two such leaders in the same syndrome must have
disjoint supports because their difference has weight at least eight.
Every weight-four error lands in this set of syndromes, and
$\binom{24}{4}=10626=1771\cdot6$. Hence every bound is attained.
The six tetrads partition the coordinates. Subtracting the six leaders
from a received word gives six equally close codewords.

An ordered pair of distinct leaders in one sextet determines an octad
with a marked four-subset. Conversely, splitting any octad at the marked
subset gives the two leaders. There are $1771\cdot6\cdot5$ pairs and
$\binom84=70$ markings per octad. Lean proves the quotient is 759,
then uses complement symmetry and double evenness to derive the counts
$1,759,2576,759,1$ at weights $0,8,12,16,24$.

### Resolve a four-error tie or complete an octad

The list decoder keeps all correction masks within radius four. The usual
radius-three decoder still returns an erasure for a tetrad. If exactly four
bits changed, a trusted location of one change selects the unique mask
containing it. An erasure flag by itself cannot supply that location.

For five prescribed positions, take four as a tetrad. The fifth belongs to
a unique partner in its sextet. Their union gives the unique containing
octad. There are 759, 253, 77, 21, 5 and 1 possible octads through zero
to five given points. The same five positions still admit 128 choices of
even sign parity. These give the signed Type II family of 97,152 distinct
points after scaling by the reciprocal of the square root of eight.

## 3. Normalize the Leech lattice before interpreting errors

For the [integer coordinate construction](https://arxiv.org/pdf/1712.07986#page=24)
the physical point is $v/\sqrt8$, where for a Golay word $c$ and
$z\in\mathbb Z^{24}$,

$$
v = \epsilon\mathbf 1 + 2c + 4z,
\qquad \epsilon\in\{0,1\},\qquad
\sum_i z_i\equiv\epsilon\pmod 2 .
$$

All numerator coordinates have common parity. Their sum is $4\epsilon$
modulo eight. The code is read from the second bit of each coordinate,
after subtracting $\epsilon$. Reducing the entire numerator modulo two
alone loses the codeword. If the numerator is written in half units, the
physical scale must be adjusted as well.

For a nonzero even numerator with $c\ne0$, the Golay weight bound forces
squared norm at least 32. For $c=0$ the even sum makes the nonzero integer
vector $z$ have squared norm at least two. An odd numerator has squared
norm at least 24 and divisible by 16, hence at least 32. Closure under
subtraction now gives squared separation at least four after scaling.
The strict unit balls are disjoint. The origin and $(4,4,0,\ldots,0)/\sqrt8$
are both at squared distance one from $(2,2,0,\ldots,0)/\sqrt8$.

For a hard observation $r$, the squared distance between canonical lifts
is $d_H(c,r)/2$. The strict real decoder recovers the exact sent lift for
at most one bit flip. At two flips it reaches the boundary. The hard
decoder still recovers the Golay class through three flips. Different
points representing that class can tie. For real observations, only a
point in the chosen codebook can be interpreted as a memory address.

The CPU search considers both parity branches of all 4,096 codewords.
It rounds each coordinate to the nearest allowed residue class. If the
sum parity is wrong it takes the cheapest single change of four. Any
repair has to change at least one coordinate by an odd multiple of four,
and every other change has nonnegative extra cost. Scores are compared
as exact pairs of rational coefficients of $1$ and $\sqrt8$. Finite floats
represent the supplied rounded values exactly. Set `numerator=True` for
input in numerator units. `nearest_leech` returns one minimizer and
`decode_leech` rejects a minimum squared distance of one or greater.

The independent shell computation generates three absolute shapes,
checks the congruences, norm 32 and uniqueness of every numerator, and
counts 1,104 of shape $4^2$, 97,152 of shape $2^8$ and 98,304 of shape
$3^1 1^{23}$. This is executable evidence for 196,560 distinct minimal
vectors. The existing Lean theorem
[`constructionB_normFourShell_ncard`](../lean/InfoGeometry/Canonical/Candidates/LeechFirstShellCount.lean)
proves the full count for the scaled Construction B shell. Global packing
optimality requires a separate argument.

## 4. Try the receivers

```python
from fractions import Fraction
from tools.infra import engram_systematic as gs

u = 0x345
w = gs.encode(u)
assert w & 0xFFF == u
assert gs.decode(w ^ 0x15) == u
assert gs.decode(w ^ 0x35) is None
assert len(gs.corrections(w ^ 0x35)) == 6
assert gs.corrections(w ^ 0x35, known_flip=0) == (0x35,)
assert gs.complete_octad(0x1F) == sum(1 << i for i in (0, 1, 2, 3, 4, 7, 10, 12))
assert gs.syndrome(w ^ 0x75) != 0 and gs.decode(w ^ 0x75) != u

v = [2 * ((w >> i) & 1) for i in range(24)]
y = [x + Fraction(1, 2) for x in v]
assert gs.decode_real_slot(y, numerator=True) == u  # 24 / 32 = 0.75
assert gs.decode_leech([2, 2] + [0]*22, numerator=True) is None

row = 15_123_890
p = gs.encode_row(row)
assert gs.decode_row(p ^ 0x15000015) == row
```

## 5. Lean theorem map

| Module | Main declarations |
| --- | --- |
| `Combinatorics.GolaySystematic` | `systematic`, `generator`, `check_bits`, `zero_iff`, `parity_orthogonal`, `detect_seven` |
| `Combinatorics.GolayPuncture` | `distance_seven`, `distance_attained`, `packing_bijective`, `perfect`, `covering_four` |
| `Combinatorics.GolayLookup` | `leader_spec`, `slot_iff`, `lookup_eq_decode`, `flagged_iff` |
| `Combinatorics.GolaySextets` | `six_tetrads`, `disjoint_tetrads`, `partition`, `six_nearest` |
| `Combinatorics.GolayOctads` | `octads`, `allowed_weights`, `weight_distribution` |
| `Combinatorics.GolaySextetDesign` | `steiner`, `octad_incidence`, `mem_corrections`, `one_or_six`, `known_flip` |
| `Combinatorics.GolaySextetsLeech` | `signed_shell_iff`, `five_points_count`, `typeII_scaled_count`, `typeII_iff` |
| `Canonical.LeechBall` | `numerator_lower`, `separation`, `decode_eq_some_iff`, `decode_lift_iff`, `no_closed_radius_one` |
| `LLM.EngramSyndrome` | `packet_correct`, `legacy_row`, `miscorrect_odd`, `continuous_slot`, `real_iff` |
| `LLM.EngramSyndromeAudit` | `first_row`, `two_labels`, `erasure_six` and the declaration audit |

`lookup_eq_decode` proves all-input equivalence inside Lean after relabeling.
`legacy_row` preserves the prior V4.1 local decisions. The earlier
23-bit group theorem applies to the existing polynomial packet format.
The new systematic packet theorem covers three errors independently in
each half. Lean specifies the lookup table extensionally and real decoding
by exact existence. The optimized Python functions are separately tested.
No runtime change to vLLM, hexacode acceleration, proof of program
equivalence or latency measurement is assumed.

For background see the [perfect code](https://errorcorrectionzoo.org/c/golay),
[extended code](https://errorcorrectionzoo.org/c/extended_golay) and
[Leech lattice](https://errorcorrectionzoo.org/c/leech).

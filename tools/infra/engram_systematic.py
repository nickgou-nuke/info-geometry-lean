#!/usr/bin/env python3
"""Systematic Golay slots and exact Leech decoding for the Engram experiment.

Bit 0 comes first. Systematic and polynomial payloads label the same 4,096
codewords differently. A sender and receiver must agree on that convention.
Leech points are returned as integer numerators v representing v / sqrt(8).
This CPU reference uses only Python's standard library and engram_golay.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import isqrt, lcm
from operator import index

if __package__:
    from . import engram_golay as legacy
else:
    import engram_golay as legacy


MASK = (1 << 12) - 1


def to_polynomial(payload):
    """Invert the first 12 coefficients of m*g by triangular elimination."""
    residual = legacy._uint(payload, 1 << 12)
    m = 0
    for i in range(12):
        # g has constant coefficient one, so lower bits stay fixed.
        if residual & (1 << i):
            residual ^= legacy.GENERATOR << i
            m |= 1 << i
    return m


def from_polynomial(message):
    """Return the systematic payload labeling this polynomial codeword."""
    return legacy.encode(message) & MASK


G = tuple(legacy.encode(to_polynomial(1 << i)) for i in range(12))


def encode(payload):
    """Multiply a row of 12 bits by G = [I | P] over F₂."""
    u = legacy._uint(payload, 1 << 12)
    w = 0
    for i, row in enumerate(G):
        if u & (1 << i):
            w ^= row
    return w


def syndrome(word):
    """Low-first r Gᵀ. Self-duality permits H = G."""
    r = legacy._uint(word, 1 << 24)
    return sum(((r & row).bit_count() & 1) << i for i, row in enumerate(G))


def encode23(payload):
    """Puncture coordinate 23, the overall parity bit."""
    return encode(payload) & ((1 << 23) - 1)


def syndrome23(word):
    """Use the 11 remaining checks after puncturing. G23 is not self-dual."""
    r = legacy._uint(word, 1 << 23)
    return (r ^ encode23(r & MASK)) >> 12


@cache
def leaders(length=24):
    """Map a syndrome to its unique leader through weight three, else None."""
    if length not in (23, 24):
        raise ValueError("expected length 23 or 24")
    check = syndrome if length == 24 else syndrome23
    table = [None] * (1 << (length - 12))
    for weight in range(4):
        for e in legacy.error_masks(weight):
            if e < (1 << length):
                s = check(e)
                if table[s] is not None:
                    raise ArithmeticError("collision between short error patterns")
                table[s] = e
    return tuple(table)


def decode(word):
    """Radius-three hard decision. Use syndrome(word) separately for detection."""
    r = legacy._uint(word, 1 << 24)
    e = leaders()[syndrome(r)]
    return None if e is None else (r ^ e) & MASK


@cache
def _correction_lists():
    """Every error mask in the closed radius-four ball, indexed by syndrome."""
    table = [[] if e is None else [e] for e in leaders()]
    for e in legacy.error_masks(4):
        table[syndrome(e)].append(e)
    return tuple(tuple(row) for row in table)


def corrections(word, *, known_flip=None):
    """Return all possible error masks of weight at most four.

    The optional zero-based bit must be known to have flipped. A flagged
    erasure alone does not imply this. An inconsistent hint yields no masks.
    """
    row = _correction_lists()[syndrome(word)]
    if known_flip is None:
        return row
    bit = 1 << legacy._uint(known_flip, 24)
    return tuple(e for e in row if e & bit)


def complete_octad(five):
    """Return the unique weight-eight codeword containing this five-bit mask."""
    five = legacy._uint(five, 1 << 24)
    if five.bit_count() != 5:
        raise ValueError("expected exactly five coordinates")
    point = five & -five
    tetrad = five ^ point
    partner, = corrections(tetrad, known_flip=point.bit_length() - 1)
    return tetrad | partner


def decode_legacy(word):
    """Decode a polynomial-format slot via the systematic table."""
    u = decode(word)
    return None if u is None else to_polynomial(u)


def encode_row(row, offset=0, size=legacy.BLOCK):
    """Frame a known head's global row with two systematic blocks."""
    offset, size = legacy._bounds(offset, size)
    x = legacy._uint(index(row) - offset, size)
    return encode(x & MASK) | (encode(x >> 12) << 24)


def decode_row(packet, offset=0, size=legacy.BLOCK, *, polynomial=False):
    """Read with the negotiated payload convention and check the table bounds."""
    offset, size = legacy._bounds(offset, size)
    w = legacy._uint(packet, 1 << 48)
    read = decode_legacy if polynomial else decode
    lo, hi = read(w % legacy.BLOCK), read(w >> 24)
    if lo is None or hi is None:
        return None
    x = lo | (hi << 12)
    return offset + x if x < size else None


def decode23(word):
    """Every punctured word has a unique center within three flips."""
    r = legacy._uint(word, 1 << 23)
    e = leaders(23)[syndrome23(r)]
    if e is None:
        raise ArithmeticError("incomplete perfect-code table")
    return (r ^ e) & MASK


def _less(p, q):
    """Compare a + b sqrt(8) pairs exactly, squaring only opposite signs."""
    a, b = p[0] - q[0], p[1] - q[1]
    if b < 0:
        return a < 0 or a * a < 8 * b * b
    if b > 0:
        return a < 0 and a * a > 8 * b * b
    return a < 0


def _coordinate(base, n, m, d):
    """Round (n + m√8)/d to base + 4ℤ and price the cheapest parity flip."""
    # For m < 0, m√8 is strictly below its truncation.
    root = isqrt(8 * m * m)
    floor = n + (root if m >= 0 else -root - 1)
    z = (floor + (2 - base) * d) // (4 * d)
    v = base + 4 * z
    delta = v * d - n
    cost = (delta * delta + 8 * m * m, -2 * delta * m)
    step = -4 if floor < v * d else 4
    penalty = (16 * d * d + 2 * delta * step * d, -2 * m * step * d)
    return v, z, cost, step, penalty


@cache
def _codewords():
    return tuple(encode(u) for u in range(4096))


def _search(y, numerator):
    try:
        y = tuple(map(Fraction, y))
    except (OverflowError, ZeroDivisionError) as e:
        raise ValueError("expected finite coordinates") from e
    if len(y) != 24:
        raise ValueError("expected 24 coordinates")
    d = lcm(*(v.denominator for v in y))
    values = [v.numerator * (d // v.denominator) for v in y]
    # In numerator units, physical coordinates acquire a factor of √8.
    inputs = [(v, 0) if numerator else (0, v) for v in values]
    best = None
    for eps in (0, 1):
        opts = [tuple(_coordinate(eps + 2 * b, n, m, d) for b in (0, 1))
                for n, m in inputs]
        for word in _codewords():
            point = []
            a = b = total = 0
            cheapest = None
            for i, pair in enumerate(opts):
                v, z, (p, q), step, penalty = pair[(word >> i) & 1]
                point.append(v)
                total += z
                a += p
                b += q
                if cheapest is None or _less(penalty, cheapest):
                    cheapest, pos, change = penalty, i, step
            # Any parity repair changes at least one z by an odd amount.
            # Other deviations have nonnegative cost, so one step suffices.
            if total % 2 != eps:
                point[pos] += change
                a += cheapest[0]
                b += cheapest[1]
            if best is None or _less((a, b), best):
                best, winner = (a, b), tuple(point)
    return winner, best, 8 * d * d


def nearest_leech(y, *, numerator=False):
    """Return one nearest numerator, breaking ties by search order.

    Input coordinates are in physical units by default. Pass numerator=True
    for coordinates of √8 y. Fractions and finite floats are interpreted
    exactly as supplied. The decoder cannot undo earlier rounding of y.
    """
    return _search(y, numerator)[0]


def decode_leech(y, *, numerator=False):
    """Return the numerator within physical squared distance < 1, else None."""
    v, score, scale = _search(y, numerator)
    return v if _less(score, (scale, 0)) else None


def decode_real_slot(y, *, numerator=False):
    """Decode the systematic codebook of canonical lifts. Reject other points."""
    v = decode_leech(y, numerator=numerator)
    if v is None or any(x not in (0, 2) for x in v):
        return None
    word = sum((x // 2) << i for i, x in enumerate(v))
    u = word & MASK
    return u if encode(u) == word else None


def minimal_numerators():
    """Enumerate the three shapes of squared norm 32 before normalization."""
    from itertools import combinations, product

    for i, j in combinations(range(24), 2):
        for a, b in product((-4, 4), repeat=2):
            v = [0] * 24
            v[i], v[j] = a, b
            yield tuple(v)
    for word in _codewords():
        bits = [(word >> i) & 1 for i in range(24)]
        if word.bit_count() == 8:
            support = [i for i, b in enumerate(bits) if b]
            for signs in product((-2, 2), repeat=7):
                v = [0] * 24
                for i, a in zip(support, signs):
                    v[i] = a
                v[support[-1]] = -2 if signs.count(-2) % 2 else 2
                yield tuple(v)
        # Flip the parity of the z sum without changing the residues mod 4.
        v = [1 - 2 * b for b in bits]
        for i in range(24):
            a = v[i]
            v[i] = -3 * a
            yield tuple(v)
            v[i] = a


def shell_counts():
    """Verify membership, norm and uniqueness. Keys name absolute shapes."""
    code, seen, counts = set(_codewords()), set(), Counter()
    names = {4: "4^2", 2: "2^8", 3: "3^1 1^23"}
    for v in minimal_numerators():
        eps = v[0] % 2
        if any(x % 2 != eps for x in v) or sum(v) % 8 != 4 * eps:
            raise ArithmeticError("invalid parity or coordinate sum")
        word = sum(((x % 4) // 2) << i for i, x in enumerate(v))
        if word not in code or sum(x * x for x in v) != 32:
            raise ArithmeticError("invalid code residues or norm")
        key = bytes(x + 4 for x in v)
        if key in seen:
            raise ArithmeticError("duplicate minimal vector")
        seen.add(key)
        counts[names[max(map(abs, v))]] += 1
    return {"shapes": dict(counts), "distinct": len(seen)}


def report():
    """Deterministic counts and boundary examples for both signal domains."""
    fours = Counter(syndrome(e) for e in legacy.error_masks(4))
    if set(fours) != {i for i, e in enumerate(leaders()) if e is None}:
        raise ArithmeticError("weight-four syndrome coverage mismatch")
    return {
        "G_low_first": [f"0x{v:06x}" for v in G],
        "polynomial_preimages": [hex(to_polynomial(1 << i)) for i in range(12)],
        "g23": {"slots": len(leaders(23)), "unassigned": leaders(23).count(None)},
        "g24": {
            "slots": len(leaders()), "unassigned": leaders().count(None),
            "four_bit_leader_multiplicity": dict(Counter(fours.values())),
            "zero_sent": [{"mask": hex(e), "syndrome": hex(syndrome(e)),
                           "payload": decode(e), "polynomial": decode_legacy(e)}
                          for e in (0x15, 0x35, 0x75, 0x800C75)],
        },
        "leech": {
            "minimal_shell": shell_counts(),
            "numerator_midpoint_rejected": decode_leech([2, 2] + [0] * 22,
                                                        numerator=True) is None,
            "physical_odd_example": decode_leech([-1.0] + [0.375] * 23),
        },
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))

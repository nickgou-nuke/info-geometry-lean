#!/usr/bin/env python3
"""Extended binary Golay protection for an Engram head's local row index.

The caller knows the layer, order, head, offset and size. The low 24 bits
of a 48-bit packet protect the low 12 payload bits. The high half protects
the other 12. Unassigned syndromes return None, as do invalid local rows.
This is an optional transport experiment. It leaves vLLM unchanged.

Bit i denotes the coefficient of X^i. As in ExtendedBinaryGolay.lean, the
low 23 bits are the coefficients of m(X) g(X) over GF(2). Bit 23 gives even
parity. The parity bits for two adjacent blocks are therefore at 23 and 47.
"""

import argparse
from collections import Counter
from functools import lru_cache
from itertools import accumulate, combinations
import json
from math import gcd
from operator import index


GENERATOR = 0xC75  # x^11 + x^10 + x^6 + x^5 + x^4 + x^2 + 1
PAYLOAD = 1 << 12
PARITY = 1 << 23
BLOCK = 1 << 24


def _uint(n, limit):
    n = index(n)
    if not 0 <= n < limit:
        raise ValueError(f"expected an integer in [0, {limit})")
    return n


def _divide(rem):
    """Polynomial quotient and remainder for a degree-at-most-22 dividend."""
    quotient = 0
    while rem.bit_length() > 11:
        shift = rem.bit_length() - 12
        quotient |= 1 << shift
        rem ^= GENERATOR << shift
    return quotient, rem


def encode(message):
    """Multiply without carries, then extend by parity."""
    m = _uint(message, PAYLOAD)
    cyclic = 0
    for i in range(12):
        if m & (1 << i):
            cyclic ^= GENERATOR << i
    return cyclic | ((cyclic.bit_count() & 1) << 23)


def syndrome(word):
    """Pack the low-23 polynomial remainder and the parity of all 24 bits."""
    w = _uint(word, BLOCK)
    return _divide(w % PARITY)[1] | ((w.bit_count() & 1) << 11)


def error_masks(weight):
    for bits in combinations(range(24), weight):
        yield sum(1 << b for b in bits)


@lru_cache(maxsize=1)
def _leaders():
    table = [None] * PAYLOAD
    for weight in range(4):
        for error in error_masks(weight):
            s = syndrome(error)
            if table[s] is not None:
                raise ArithmeticError("two radius-three errors share a syndrome")
            table[s] = error
    return tuple(table)


def decode(word):
    """Correct up to three bit errors and flag exactly four. Five can miscorrect."""
    w = _uint(word, BLOCK)
    error = _leaders()[syndrome(w)]
    if error is None:
        return None
    fixed = w ^ error
    m, rem = _divide(fixed % PARITY)
    if rem or fixed.bit_count() & 1:
        raise ArithmeticError("residual syndrome after correction")
    return m


def _bounds(offset, size):
    offset, size = index(offset), index(size)
    if offset < 0 or not 1 <= size <= BLOCK:
        raise ValueError("invalid head offset or size")
    return offset, size


def encode_row(row, offset=0, size=BLOCK):
    """Convert a global row into a protected local index for a known head."""
    offset, size = _bounds(offset, size)
    local = _uint(index(row) - offset, size)
    return encode(local % PAYLOAD) | (encode(local >> 12) << 24)


def decode_row(packet, offset=0, size=BLOCK):
    """Return a global row or an erasure. Never use an unchecked local index."""
    offset, size = _bounds(offset, size)
    w = _uint(packet, BLOCK * BLOCK)
    lo, hi = decode(w % BLOCK), decode(w >> 24)
    if lo is None or hi is None:
        return None
    local = (hi << 12) | lo
    return offset + local if local < size else None


def _v41():
    if __package__:
        from . import engram_v41 as ev
    else:
        import engram_v41 as ev
    return ev


def _band_sizes(sizes):
    sizes = tuple(map(index, sizes))
    if len(sizes) != 8 or any(not 16000000 <= p <= BLOCK for p in sizes):
        raise ValueError("expected eight Flash-sized moduli")
    if any(gcd(p, q) != 1 for p, q in combinations(sizes, 2)):
        raise ValueError("head moduli must be pairwise coprime")
    return sizes


def encode_band(sizes, word):
    """Eight local packets for one bounded rolling word, ordered by head."""
    m = _uint(word, 1 << 63)
    return tuple(encode_row(m % p) for p in _band_sizes(sizes))


def decode_band(sizes, packets):
    """Return the unique word at total Hamming distance <= 23 or None.

    At most five packets can have four or more errors within this radius.
    Any surviving triple supplies a CRT candidate. Compare against all 384
    received bits, including bits in packets flagged by the inner decoder.
    A different mixed word changes at least six packets by at least eight
    bits each. Exactly 24 bit flips always cause rejection.
    """
    sizes = _band_sizes(sizes)
    packets = tuple(_uint(w, BLOCK * BLOCK) for w in packets)
    if len(packets) != 8:
        raise ValueError("expected eight packets")
    rows = [decode_row(w, 0, p) for p, w in zip(sizes, packets)]
    live = len(rows) - rows.count(None)
    if live < 3:
        return None
    # A candidate may disagree with every surviving head outside its triple.
    words = _v41().candidates(sizes, rows, errors=live - 3)
    matches = []
    for m in words:
        distance = sum((a ^ b).bit_count() for a, b in zip(packets, encode_band(sizes, m)))
        if distance <= 23:
            matches.append(m)
    return matches[0] if len(matches) == 1 else None


def protect_history(layer, tokens):
    """Encode five chronological compressed IDs as six groups of eight packets."""
    ev = _v41()
    sizes, mult = _layout(layer)
    tokens = tuple(index(t) for t in tokens)
    if len(tokens) != 5:
        raise ValueError("five compressed IDs required")
    offsets = list(accumulate(sizes, initial=0))
    bands = []
    for start in (0, 1):
        rows = ev.addresses(tokens[start:start + 4], sizes, mult)
        for i in (0, 8, 16):
            bands.append(tuple(encode_row(rows[j], offsets[j], sizes[j]) for j in range(i, i + 8)))
    return tuple(bands)


def _layout(layer):
    for number, sizes, mult in _v41().layouts():
        if number == layer:
            return sizes, mult
    raise ValueError("unknown Flash layer")


def recover_history(layer, bands):
    """Decode the six groups, rejecting inconsistent or out-of-radius observations."""
    sizes, mult = _layout(layer)
    if len(bands) != 6:
        raise ValueError("six bands required")
    ev = _v41()
    offsets = list(accumulate(sizes, initial=0))
    rows = [[], []]
    for t, packets in enumerate(bands):
        i = 8 * (t % 3)
        word = decode_band(sizes[i:i + 8], packets)
        if word is None:
            return None
        rows[t // 3].extend(offsets[j] + word % sizes[j] for j in range(i, i + 8))
    try:
        return ev.recover_five(sizes, mult, *rows)
    except ValueError:
        return None


def _first_bits(mask, count):
    """Take the lowest set bits of a weight-eight codeword for boundary tests."""
    if mask.bit_count() != 8:
        raise ArithmeticError("expected an octad")
    for _ in range(8 - count):
        mask ^= 1 << (mask.bit_length() - 1)
    return mask


def _wrong_delta(local, size):
    # Flip one valid payload bit even on the final row of an odd-sized head.
    return 1 if (local ^ 1) < size else 1 << 23


def _damage(rows, sizes):
    """One erasure, two wrong rows and five repaired rows per group of eight."""
    if len(rows) != 24 or len(sizes) != 24:
        raise ValueError("expected three eight-head bands")
    got = []
    for h, (row, off, size) in enumerate(zip(rows, accumulate(sizes, initial=0), sizes)):
        packet = encode_row(row, off, size)
        if h % 8 == 0:
            mask = 0b1111
            expected = None
        elif h % 8 in (1, 2):
            local = row - off
            delta = _wrong_delta(local, size)
            mask = _first_bits(encode_row(delta), 5)
            expected = off + (local ^ delta)
        else:
            mask = 0b111 | (0b111 << 24)
            expected = row
        actual = decode_row(packet ^ mask, off, size)
        if actual != expected:
            raise ArithmeticError("unexpected inner-decoder result")
        got.append(actual)
    return got


def _distance_replay(rows, sizes):
    """Inject 5+5+5+5+3 flips per band, then test an additional bit flip."""
    repaired = []
    offsets = list(accumulate(sizes, initial=0))
    for i in (0, 8, 16):
        ps = sizes[i:i+8]
        local = [rows[j] - offsets[j] for j in range(i, i + 8)]
        masks = [_first_bits(encode_row(_wrong_delta(r, p)), 5)
                 for r, p in zip(local[:4], ps[:4])] + [7, 0, 0, 0]
        received = [encode_row(r) ^ mask for r, mask in zip(local, masks)]
        hard = [decode_row(w, 0, p) for p, w in zip(ps, received)]
        if None in hard or sum(a != b for a, b in zip(hard, local)) != 4:
            raise ArithmeticError("expected four wrong inner decisions")
        m = decode_band(ps, received)
        if m is None or [m % p for p in ps] != local:
            raise ArithmeticError("full-distance repair failed")
        repaired.extend(offsets[i + j] + m % p for j, p in enumerate(ps))
        received[4] ^= 8
        if decode_band(ps, received) is not None:
            raise ArithmeticError("expected rejection at distance 24")
    return repaired


def v41_report():
    """Compose with the existing CRT overlap decoder. This part needs NumPy."""
    ev = _v41()
    tokens = [ev.VOCAB - 1, 31, 0, 501, 893]
    out = []
    for layer, sizes, multipliers in ev.layouts():
        pair = [ev.addresses(tokens[i:i+4], sizes, multipliers) for i in (0, 1)]
        received = [_damage(rows, sizes) for rows in pair]
        result = ev.recover_five(sizes, multipliers, *received, errors=2)
        if result != tokens:
            raise ArithmeticError("outer decoder failed")
        counts = Counter("erased" if b is None else "repaired" if a == b else "wrong"
                         for x, y in zip(pair, received) for a, b in zip(x, y))
        repaired = [_distance_replay(rows, sizes) for rows in pair]
        replay = ev.recover_five(sizes, multipliers, *repaired)
        if replay != tokens:
            raise ArithmeticError("full-distance overlap replay failed")
        out.append({"layer": layer, "inner_head_counts": dict(counts), "decoded": result,
                    "distance_replay": {"flips_per_band": [5, 5, 5, 5, 3, 0, 0, 0],
                                        "wrong_inner_rows_per_band": 4,
                                        "rejects_24": True, "decoded": replay}})
    return out


def report(with_v41=False):
    """Enumerate all messages, then test errors through weight four at zero."""
    weights = Counter(encode(m).bit_count() for m in range(PAYLOAD))
    checks = []
    for weight in range(5):
        expected = 0 if weight < 4 else None
        seen = 0
        for error in error_masks(weight):
            if decode(error) != expected:
                raise ArithmeticError("incorrect error classification")
            seen += 1
        checks.append(seen)
    mid, wrong = (_first_bits(encode(1), i) for i in (4, 5))
    result = {
        "generator": hex(GENERATOR),
        "generator_rows_low_to_high": [hex(encode(1 << i)) for i in range(12)],
        "weight_counts": dict(weights),
        "unused_syndromes": _leaders().count(None),
        "masks_checked_at_zero_by_weight": checks,
        "boundary_at_zero": {"midpoint": hex(mid), "four_decoded": decode(mid),
                             "five_flips": hex(wrong), "five_decoded": decode(wrong)},
    }
    if with_v41:
        result["v41"] = v41_report()
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--v41", action="store_true", help="include the Flash CPU replay")
    print(json.dumps(report(parser.parse_args().v41), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""CPU witnesses for clean compressed windows and the standard head-sharded path.

Model constants follow deepseek-ai/DeepSeek-V4.1-Flash/config.json, text_config.
Source: vllm-project/vllm c9f30c6ebcc0d7313ac5d364153de3fcac7c5936,
vllm/models/deepseek_v41/common/engram.py. No model weights or GPU are needed.
The CRT decoder is an external diagnostic. vLLM retrieves rows directly.
"""
from itertools import accumulate, combinations, islice
import json
import math
from operator import index

import numpy as np

LIMIT = 2**63
VOCAB = 99092
ROWS = {1: 384006168, 14: 384016682}
COUNTS = (7, 0, 5, 1)  # From tests/distributed/test_engram_dp_shard.py.
ROW_BYTES = {"fp8": 256 + 8, "mxfp4": 128 + 8}  # Eight block-32 scales.


def primes():
    # Equal starting ranges and a common seen set give one increasing stream.
    n = 16000001
    while True:
        if all(n % d for d in range(3, math.isqrt(n) + 1, 2)):
            yield n
        n += 2


def layouts():
    stream = primes()
    for layer, rows in ROWS.items():
        sizes = list(islice(stream, 24))
        if sum(sizes) != rows:
            raise ValueError("prime schedule differs from checkpoint")
        rng = np.random.default_rng(10007 * layer)
        r = rng.integers(0, (LIMIT - 1) // VOCAB // 2, size=4, dtype=np.int64)
        yield layer, sizes, (2 * r + 1).tolist()


def addresses(tokens, sizes, mult):
    """Chronological window of four valid compressed IDs, no mask or padding."""
    tokens = [index(x) for x in tokens]
    sizes = [index(p) for p in sizes]
    mult = [index(m) for m in mult]
    if len(tokens) != 4 or any(not 0 <= x < VOCAB for x in tokens):
        raise ValueError("four valid compressed IDs required")
    out, mix, offset = [], 0, 0
    for i, token in enumerate(reversed(tokens)):
        mix ^= token * mult[i]
        if i:
            for p in sizes[8 * (i - 1):8 * i]:
                out.append(offset + mix % p)
                offset += p
    return out


def candidates(sizes, received, errors):
    """List all words within the disagreement budget. None denotes an erasure."""
    if len(sizes) != 8 or len(received) != 8:
        raise ValueError("expected one band of eight heads")
    # Use arbitrary-precision arithmetic even for NumPy integer inputs.
    errors = index(errors)
    live = [(index(p), index(r)) for p, r in zip(sizes, received) if r is not None]
    if errors < 0 or len(live) - errors < 3:
        raise ValueError("need at least three agreements")
    found = set()
    for triple in combinations(live, 3):
        product = math.prod(p for p, _ in triple)
        if product < LIMIT:
            raise ValueError("insufficient CRT range")
        terms = ((product // p, p, r) for p, r in triple)
        x = sum(q * pow(q, -1, p) * r for q, p, r in terms) % product
        if x < LIMIT and sum(x % p != r for p, r in live) <= errors:
            found.add(x)
    return sorted(found)


def words(sizes, ids, errors=0):
    if len(ids) != 24:
        raise ValueError("expected 24 global row IDs")
    sizes = [index(p) for p in sizes]
    residues = [None if row is None else index(row) - off
                for row, off in zip(ids, accumulate(sizes, initial=0))]
    for i in (0, 8, 16):
        matches = candidates(sizes[i:i+8], residues[i:i+8], errors)
        if len(matches) != 1:
            raise ValueError("inconsistent or ambiguous band")
        yield matches[0]


def recover_five(sizes, mult, before, after, errors=0):
    """Invert adjacent clean windows, optionally repairing row IDs per order."""
    mult = [index(m) for m in mult]
    u, v, w = words(sizes, before, errors)
    a, b, c = words(sizes, after, errors)

    def extract(product, multiplier):
        x, r = divmod(product, multiplier)
        if r or x >= VOCAB:
            raise ValueError("invalid compressed product")
        return x

    oldest = extract(w ^ v, mult[3])
    old = extract(v ^ u, mult[2])
    if c ^ b != old * mult[3]:
        raise ValueError("incompatible overlapping windows")
    middle = extract(b ^ a, mult[2])
    prev = extract(u ^ (middle * mult[1]), mult[0])
    now = extract(a ^ (prev * mult[1]), mult[0])
    return [oldest, old, middle, prev, now]


def probe_band(p):
    """Exercise both sides of the distance-six correction bound."""
    z = p[0] * p[1]
    right = [z % q for q in p]
    midpoint = right[:5] + [0] * 3
    ambiguous = candidates(p, midpoint, 3)
    if not (0 < z < LIMIT and 0 in ambiguous and z in ambiguous):
        raise ValueError("missing radius-three ambiguity")
    return {"two_head_alias": [0, z], "minimum_triple_product": math.prod(p[:3]),
            "midpoint": midpoint, "radius_three_candidates": ambiguous}


def exchange(sizes, batches, tp):
    """Simulate padded DP gather, local lookup, DP selection and TP concatenation."""
    dp, heads = len(batches), len(sizes)
    if min(tp, dp, heads) < 1:
        raise ValueError("empty topology")
    shards = tp * dp
    width = (heads + shards - 1) // shards
    if (shards - 1) * width >= heads:
        raise ValueError("empty final head shard")
    slot = max(map(len, batches))
    padded = [row for batch in batches for row in batch + [None] * (slot - len(batch))]
    bounds = list(accumulate(sizes, initial=0))
    rows, tp_buffers = [], []
    for t in range(tp):
        buffer = []
        for d in range(dp):
            start = (t * dp + d) * width
            stop = min(start + width, heads)
            rows.append(bounds[stop] - bounds[start])
            for ids in padded:
                for h in range(start, start + width):
                    if ids is None or h >= heads:
                        buffer.append(None)
                    else:
                        if len(ids) != heads or not bounds[h] <= ids[h] < bounds[h+1]:
                            raise ValueError("row outside its head")
                        # Injective virtual table with local indexing.
                        local = ids[h] - bounds[start]
                        buffer.append(2 * (bounds[start] + local) + 1)
        tp_buffers.append(buffer)
    for r, batch in enumerate(batches):
        for i, ids in enumerate(batch):
            token = r * slot + i
            out = [buf[((col // width) * len(padded) + token) * width + col % width]
                   for buf in tp_buffers for col in range(dp * width)]
            if out[:heads] != [2 * row + 1 for row in ids] or any(
                    v is not None for v in out[heads:]):
                raise ValueError("row exchange mismatch")
    return {"tp": tp, "dp": dp, "counts": list(map(len, batches)), "slot": slot,
            "heads_per_shard": width, "trimmed_heads": width * shards - heads,
            "rows_per_rank": rows, "live_values_checked": sum(map(len, batches)) * heads}


def report():
    xs = [VOCAB - 1, 31, 0, 501, 893]
    layers, rank_rows = [], [0] * 8
    for layer, sizes, mult in layouts():
        pair = [addresses(xs[:4], sizes, mult), addresses(xs[1:], sizes, mult)]
        damaged = [ids.copy() for ids in pair]
        for ids in damaged:
            for i in (0, 8, 16):
                ids[i] = None
                for j in (i+1, i+2):
                    ids[j] += 1 if ids[j] + 1 < sum(sizes[:j+1]) else -1
        clean = recover_five(sizes, mult, *pair)
        repaired = recover_five(sizes, mult, *damaged, errors=2)
        if clean != xs or repaired != xs:
            raise ValueError("failed ID recovery")

        def batch(replica, n):
            return [addresses([replica, i, 17, replica * 100 + i], sizes, mult)
                    for i in range(n)]

        batches = [batch(r, n) for r, n in enumerate(COUNTS)]
        standard = exchange(sizes, batches, 2)
        rank_rows = [a + b for a, b in zip(rank_rows, standard["rows_per_rank"])]
        layers.append({"layer": layer, "primes": sizes, "multipliers": mult,
                       "offsets": list(accumulate(sizes, initial=0))[:-1],
                       "bands": [probe_band(sizes[i:i+8]) for i in (0, 8, 16)],
                       "addresses": pair, "decoded": clean, "repaired": repaired,
                       "tp2_dp4": standard, "tail_case": exchange(sizes, batches + [batch(4, 2)], 1)})
    storage = {}
    for fmt, stride in ROW_BYTES.items():
        total = stride * sum(ROWS.values())
        storage[fmt] = {"row_bytes": stride, "one_copy": total, "four_replicas": 4 * total,
                        "tp2_dp4_by_rank": [stride * n for n in rank_rows]}
    return {"compressed_ids": xs, "layers": layers, "table_payload_bytes": storage}


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))

#!/usr/bin/env python3
"""Finite address audit for deepseek-ai/Engram, engram_demo_v1.py at fb7f84a2.

The prime schedule follows the demo. The token alphabet is deliberately local.
Each enumerated word is a full chronological history, with no padding or label.
This script evaluates addresses only. It does not load weights or a tokenizer.
"""
import argparse
from collections import Counter, defaultdict
import hashlib
import json
import math
from pathlib import Path

import numpy as np

if __package__:
    from tools.infra import proof_ngram as ng
else:
    import proof_ngram as ng

MAX = (1 << 63) - 1


def primes():
    # All four default groups start at 129280 * 5 and share a seen-prime set.
    n = 129280 * 5
    while True:
        if all(n % d for d in range(2, math.isqrt(n) + 1)):
            yield n
        n += 1


def schedule():
    stream = primes()
    for layer in (1, 15):
        for width in (2, 3):
            p = [next(stream) for _ in range(8)]
            a, b = math.prod(p[:3]), math.prod(p[:4])
            if not a <= MAX < b:
                raise ValueError("unexpected CRT range")
            yield {"layer": layer, "width": width, "moduli": p,
                   "product3": a, "product4": b, "product8": math.prod(p),
                   "three_head_mix_witness": [0, a], "fourth_residues": [0, a % p[3]]}


def histories(size, width, multipliers):
    # Integers index all words in lexicographic order. Low digit = newest token.
    code = np.arange(size ** width, dtype=np.int64)
    mix = np.zeros_like(code)
    for m in multipliers[:width]:
        if m <= 0 or m * (size - 1) > MAX:
            raise ValueError("out-of-range token product")
        mix ^= (code % size) * m
        code //= size
    return mix


def census(keys, names, width, pair_keys=None):
    """Count distinct keys, unordered colliding pairs and one concrete witness."""
    # A triple's last two tokens have index i % size² in the bigram array.
    if pair_keys is not None:
        keys = np.rec.fromarrays((np.tile(pair_keys, len(names)), keys), names="pair,triple")
    idx = np.argsort(keys, kind="stable")
    ordered = keys[idx]
    repeats = np.flatnonzero(ordered[:-1] == ordered[1:])
    result = {"classes": len(keys) - len(repeats), "colliding_pairs": 0}
    if len(repeats):
        sizes = np.unique(ordered, return_counts=True)[1]
        result["colliding_pairs"] = int((sizes * (sizes - 1)).sum()) // 2
        i = int(repeats[0])
        result["example"] = [
            [names[d] for d in np.unravel_index(k, (len(names),) * width)]
            for k in idx[i:i + 2]
        ]
        result["example_key"] = ordered[i].tolist()
    return result


def traffic(rows, keys, names):
    """Compare support on all alphabet pairs, including unobserved pairs."""
    buckets = defaultdict(Counter)
    groups = defaultdict(list)
    for i, counts in rows.items():
        buckets[keys[i]].update(counts)
        a, b = divmod(i, len(names))
        groups[keys[i]].append([names[a], names[b]])
    return {
        "occupied_buckets": len(buckets),
        "merged_histories": [{"key": int(k), "histories": v} for k, v in groups.items() if len(v) > 1],
        "queries_with_changed_support": sum(
            rows.get(i, {}).keys() != buckets.get(k, {}).keys() for i, k in enumerate(keys)
        ),
        "complete_recall_budget": max(map(len, buckets.values())),
        "best_training_hits_at_3": sum(
            sum(n for _, n in row.most_common(3)) for row in buckets.values()
        ),
    }


def run(names, groups, rows=None, toy=False):
    size = len(names)
    records = []
    pairs = {}
    for group in groups:
        layer, width, p = group["layer"], group["width"], group["moduli"]
        if toy:
            multipliers = [1, 3, 5]  # deliberate XOR alias for (0,3) and (1,0)
        else:
            rng = np.random.default_rng(10007 * layer)
            r = rng.integers(0, max(1, MAX // size // 2), size=3, dtype=np.int64)
            multipliers = (2 * r + 1).tolist()
        mix = histories(size, width, multipliers)
        # By CRT, one residue modulo the product has exactly the same fibers as
        # the head tuple. From four heads onward this is simply the original mix.
        keys = {f"first_{h}": mix % math.prod(p[:h]) for h in (1, 2, 3)}
        keys["mix_and_4_to_8"] = mix
        record = {"layer": layer, "width": width, "multipliers": multipliers,
                  "words": len(mix),
                  "census": {k: census(v, names, width) for k, v in keys.items()}}
        if width == 2:
            pairs[layer] = keys
            if rows:
                record["training"] = {k: traffic(rows, v, names) for k, v in keys.items()}
        else:
            record["joint_census"] = {
                k: census(v, names, width, pairs[layer][k]) for k, v in keys.items()
            }
        records.append(record)
    return records


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=Path, help="optional tactic-heads.v1 training index")
    args = parser.parse_args()
    names = sorted(ng.HEADS)
    if len(names) != 77:
        parser.error("expected the PR 523 alphabet of 77 heads")
    groups = list(schedule())
    result = {"max_nonnegative_int64": MAX, "schedule": groups,
              "alphabet_by_id": names, "numpy": np.__version__,
              "toy_ids_0_to_7": run(list(range(8)), groups[:2], toy=True)}
    rows = {}
    if args.index:
        commit, split, table = ng.load_index(args.index)
        ids = {name: i for i, name in enumerate(names)}
        for key, counts in table.items():
            if len(key) == 2:
                if any(token not in ids for token in key):
                    parser.error("two-token history outside the PR alphabet")
                a, b = map(ids.__getitem__, key)
                rows[a * len(names) + b] = counts
        if not rows:
            parser.error("index has no two-token histories")
        result["index"] = {
            "commit": commit, "split": split,
            "sha256": hashlib.sha256(args.index.read_bytes()).hexdigest(),
            "windows": sum(sum(row.values()) for row in rows.values()),
            "unhashed": traffic(rows, range(len(names) ** 2), names),
        }
    result["proof_alphabet"] = run(names, groups, rows)
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

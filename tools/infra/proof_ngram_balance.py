#!/usr/bin/env python3
"""Compare lexical next-head rankings on matched two-head histories.

Fit the observed training alphabet only. Empirical ranking uses C + epsilon
(which leaves count order unchanged). The blend is the normalized geometric
mean of that row and its balanced counterpart. This measures lexical recall,
with no suffix backoff or Lean proof-validity inference.
"""
from __future__ import annotations

import argparse
import json
import math
import re
import tarfile
from collections import Counter, defaultdict
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from pathlib import Path

if __package__:
    from tools.infra import proof_ngram as ng
else:
    import proof_ngram as ng

POLICIES = ("empirical", "balanced", "blend", "tie_break")
TOLERANCE = 1e-13
BUDGETS = (1, 3, 5)


def _normalize(values: list[float]) -> list[float]:
    mass = math.fsum(values)
    return [x / mass for x in values]


def _balance(matrix: list[list[float]]) -> tuple[list[list[float]], int, float]:
    """Alternate to row masses 1/m and column masses 1/n, checking both."""
    m, n = len(matrix), len(matrix[0])
    for step in range(1, 1001):
        rows = [[x / m for x in _normalize(row)] for row in matrix]
        scales = [1 / (n * math.fsum(col)) for col in zip(*rows)]
        matrix = [[x * scale for x, scale in zip(row, scales)] for row in rows]
        error = max(
            max(abs(m * math.fsum(row) - 1) for row in matrix),
            max(abs(n * math.fsum(col) - 1) for col in zip(*matrix)),
        )
        if error <= TOLERANCE:
            return matrix, step, error
    raise ValueError(f"IPFP failed to converge in {step} iterations (relative error {error})")


@dataclass
class Rankings:
    heads: tuple[str, ...]
    fallback: list[str]
    empirical: dict[ng.History, list[float]]
    balanced: dict[ng.History, list[float]]
    iterations: int
    max_relative_error: float

    def rank(self, history: tuple[str, str], policy: str) -> list[str]:
        """Break probability ties at 12 decimals by head name.

        For unseen histories every policy uses the same unconditional training
        counts. The matched evaluation below excludes these histories.
        """
        if policy not in POLICIES:
            raise ValueError(f"Unknown ranking policy: {policy}")
        if history not in self.empirical:
            return self.fallback.copy()
        scores = self.empirical[history]
        if policy == "tie_break":
            balanced = _normalize(self.balanced[history])
            return [head for _, _, head in sorted(
                (-round(emp, 12), -round(bal, 12), head)
                for emp, bal, head in zip(scores, balanced, self.heads)
            )]
        if policy != "empirical":
            balanced = _normalize(self.balanced[history])
            scores = balanced if policy == "balanced" else _normalize(
                [math.sqrt(x * y) for x, y in zip(scores, balanced)]
            )
        return [head for _, head in sorted(
            (-round(score, 12), head) for score, head in zip(scores, self.heads)
        )]


def fit(table: ng.Table, epsilon: float = 0.1) -> Rankings:
    """Fit a rectangular positive table, ignoring global and one-head copies."""
    if not math.isfinite(epsilon) or epsilon <= 0:
        raise ValueError("epsilon must be positive and finite")
    keys = sorted(key for key in table if len(key) == 2)
    if not keys:
        raise ValueError("Need at least one two-head training history")
    totals = Counter()
    for key in keys:
        ng.validate_counts(table[key])
        totals.update(table[key])
    heads = tuple(sorted(totals))
    matrix = [[table[key].get(head, 0) + epsilon for head in heads] for key in keys]
    balanced, steps, error = _balance(matrix)
    return Rankings(heads, ng.ranked(totals), dict(zip(keys, map(_normalize, matrix))),
                    dict(zip(keys, balanced)), steps, error)


def _entropy(row: Mapping[str, int]) -> float:
    total = sum(row.values())
    return -math.fsum((count / total) * math.log2(count / total) for count in row.values())


def _training_stats(rows: ng.Table) -> dict:
    """Plug-in entropies in bits. Weight contexts by their logged frequency."""
    totals = Counter()
    for row in rows.values():
        totals.update(row)
    n = totals.total()
    hh = rows.get(("have", "have"), {})
    return {
        "windows": n, "contexts": len(rows), "observed_heads": len(totals),
        "H(A)": _entropy(totals),
        "H(A|K)": math.fsum(sum(row.values()) * _entropy(row) for row in rows.values()) / n,
        "have_have": {"windows": sum(hh.values()), "support": len(hh),
                      "H(A|have,have)": _entropy(hh) if hh else None},
    }


def benchmark(files: Iterable[tuple[str, str]], table: ng.Table, topic: bool,
              epsilon: float = 0.1) -> dict:
    """Check training provenance and score every held-out label on seen keys."""
    train, test = defaultdict(Counter), defaultdict(Counter)
    for path, source in files:
        dest = test if ng.heldout(path, topic) else train
        for history, label, _ in ng.examples(source):
            dest[history][label] += 1
    if train != {key: row for key, row in table.items() if len(key) == 2}:
        raise ValueError("Two-head index differs from the training split at its source commit")
    model = fit(table, epsilon)
    total = sum(row.total() for row in test.values())
    seen = sorted(test.keys() & train.keys())
    matched = sum(test[key].total() for key in seen)
    results = {}
    for policy in POLICIES:
        hits = Counter()
        for key in seen:
            ranked = model.rank(key, policy)
            for k in BUDGETS:
                hits[k] += sum(test[key][head] for head in ranked[:k])
        results[policy] = {
            f"top_{k}": {"hits": hits[k], "pct": round(100 * hits[k] / matched, 3) if matched else None}
            for k in BUDGETS
        }
    return {
        "training": _training_stats(train),
        "ipfp": {"epsilon": epsilon, "iterations": model.iterations, "tolerance": TOLERANCE,
                 "max_relative_error": model.max_relative_error, "marginals": "uniform"},
        "heldout": {"windows": total, "seen_history_windows": matched,
                    "coverage_pct": round(100 * matched / total, 3) if total else None,
                    "seen_history_recall": results},
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", required=True, type=Path)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--epsilon", type=float, default=0.1)
    args = parser.parse_args(argv)
    try:
        commit, split, table = ng.load_index(args.index)
        if not re.fullmatch(r"[0-9a-f]{40}|[0-9a-f]{64}", commit):
            raise ValueError("Expected a full Git commit hash")
        result = benchmark(ng.sources(args.repo, commit), table, split == "topic", args.epsilon)
    except (OSError, ValueError, TypeError, KeyError, ArithmeticError, tarfile.TarError) as err:
        parser.error(str(err))
    print(json.dumps({"source_commit": commit, "split": split, **result}, sort_keys=True, indent=2))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

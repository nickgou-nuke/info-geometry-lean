"""Permutation mask diagnostics and exact-form entropic selection on disjoint matchings.

A permutation p sends row i to column p[i]. Tables have unit row and column
sums. The objective is the cost of the matrix plus epsilon times sum(P log P).
This solver intentionally accepts only pairwise edge-disjoint permutations.
"""
from dataclasses import dataclass
from decimal import Decimal, localcontext
from math import factorial

Permutation = tuple[int, ...]
Table = tuple[tuple[Decimal, ...], ...]


def _family(n, rows):
    if not isinstance(n, int) or isinstance(n, bool) or n < 0:
        raise ValueError("n must be a nonnegative integer")
    family = frozenset(tuple(row) for row in rows)
    for row in family:
        if (len(row) != n or any(type(j) is not int for j in row) or
                set(row) != set(range(n))):
            raise ValueError("expected permutations of range(n)")
    return family


@dataclass(frozen=True)
class MaskReport:
    edges: tuple[frozenset[int], ...]
    count: int
    extra: Permutation | None

    @property
    def exact(self):
        return self.extra is None


def mask_report(n: int, rows) -> MaskReport:
    """Decide expressibility, returning one forbidden recombination when it fails.

    Enumerate perfect matchings of the union mask until the first missing one.
    Checking large explicit permutation sets can be expensive. Duplicate
    derivations with the same permutation are collapsed to a single vertex.
    """
    family = _family(n, rows)
    edges = tuple(frozenset(p[i] for p in family) for i in range(n))
    order = sorted(range(n), key=lambda i: len(edges[i]))
    assignment = [-1] * n

    def missing(k, used):
        if k == n:
            p = tuple(assignment)
            return p if p not in family else None
        i = order[k]
        for j in sorted(edges[i]):
            if used & (1 << j):
                continue
            assignment[i] = j
            witness = missing(k + 1, used | (1 << j))
            if witness is not None:
                return witness
        return None

    # When n=0 the empty permutation is accepted by every possible mask.
    return MaskReport(edges, len(family), None if len(family) == factorial(n) else missing(0, 0))


@dataclass(frozen=True)
class AlignmentResult:
    plan: Table
    probabilities: tuple[tuple[Permutation, Decimal], ...]


def disjoint_optimum(cost, epsilon, rows, *, digits=70) -> AlignmentResult:
    """Stable exponential weights over disjoint matchings, using Decimal arithmetic.

    For n rows, H(P) = n H(w) on this hull. Weights use mean costs, so the
    denominator of the exponent for a *sum* of edge costs is n * epsilon.
    Use finite Decimal, integer, or decimal string inputs for reproducibility.
    """
    with localcontext() as context:
        context.prec = digits
        c = tuple(tuple(Decimal(x) for x in row) for row in cost)
        n = len(c)
        eps = Decimal(epsilon)
        if not n or any(len(row) != n for row in c) or not eps.is_finite() or eps <= 0:
            raise ValueError("expected a nonempty square cost and positive finite epsilon")
        if not all(x.is_finite() for row in c for x in row):
            raise ValueError("nonfinite costs")
        family = sorted(_family(n, rows))
        if not family:
            raise ValueError("empty feasible set")
        if any(len({p[i] for p in family}) != len(family) for i in range(n)):
            raise ValueError("overlapping alignments require a different entropy objective")
        totals = [sum(c[i][j] for i, j in enumerate(p)) for p in family]
        low = min(totals)
        raw = [((low - x) / (n * eps)).exp() for x in totals]
        norm = sum(raw)
        weights = tuple((p, r / norm) for p, r in zip(family, raw))
        plan = [[Decimal(0)] * n for _ in range(n)]
        for p, w in weights:
            for i, j in enumerate(p):
                plan[i][j] = w
        return AlignmentResult(tuple(map(tuple, plan)), weights)

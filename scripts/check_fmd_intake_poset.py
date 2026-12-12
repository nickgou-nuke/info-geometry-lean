#!/usr/bin/env python3
"""Exhaustive finite check of the twelve-node graph in the FMD intake.

This is Python computational evidence about the supplied graph. It is neither
a Lean proof nor the declaration dependency DAG of the FMD Lean owners.
"""
from __future__ import annotations

from collections import Counter
from itertools import combinations
import json


NODES = tuple(range(12))
COVERS = (
    (0, 1), (0, 2), (1, 3), (1, 4), (1, 5), (2, 4), (2, 5), (2, 6),
    (3, 7), (3, 9), (4, 8), (4, 10), (5, 7), (5, 8), (6, 7),
    (7, 10), (8, 9), (9, 11), (10, 11),
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise RuntimeError(message)


def main() -> None:
    reach = {(n, n) for n in NODES} | set(COVERS)
    for k in NODES:
        for i in NODES:
            for j in NODES:
                if (i, k) in reach and (k, j) in reach:
                    reach.add((i, j))
    require(all(i == j or (j, i) not in reach for i, j in reach), "cycle")
    require(all((n, 11) in reach for n in NODES), "11 is not a greatest element")
    for a, b in COVERS:
        require(not any(k not in (a, b) and (a, k) in reach and (k, b) in reach
                        for k in NODES), "listed edge is not a cover")
    require(all((a, b) in COVERS or any(k not in (a, b) and
                (a, k) in reach and (k, b) in reach for k in NODES)
                for a, b in reach if a != b), "missing cover")

    def minimal(elements: set[int]) -> list[int]:
        return sorted(x for x in elements if not any(
            y != x and (y, x) in reach for y in elements))

    def maximal(elements: set[int]) -> list[int]:
        return sorted(x for x in elements if not any(
            y != x and (x, y) in reach for y in elements))

    def minimal_upper(a: int, b: int) -> list[int]:
        return minimal({n for n in NODES if (a, n) in reach and (b, n) in reach})

    def maximal_lower(a: int, b: int) -> list[int]:
        return maximal({n for n in NODES if (n, a) in reach and (n, b) in reach})

    antichains = []
    for mask in range(1 << len(NODES)):
        subset = tuple(n for n in NODES if mask & (1 << n))
        if all((a, b) not in reach and (b, a) not in reach
               for a, b in combinations(subset, 2)):
            antichains.append(subset)
    counts = dict(sorted(Counter(map(len, antichains)).items()))
    require(counts == {0: 1, 1: 12, 2: 17, 3: 5, 4: 1}, "antichain counts")
    require([a for a in antichains if len(a) == 4] == [(3, 4, 5, 6)],
            "maximum antichain")
    require(minimal_upper(1, 2) == [4, 5], "upper bounds of 1,2")
    require(minimal_upper(4, 5) == [8, 10], "upper bounds of 4,5")
    require(minimal_upper(9, 10) == [11], "join of 9,10")
    require(maximal_lower(9, 10) == [3, 4, 5], "lower bounds of 9,10")

    successors = {n: [b for a, b in COVERS if a == n] for n in NODES}

    def chain_lengths(n: int) -> set[int]:
        if not successors[n]:
            return {0}
        return {1 + length for child in successors[n] for length in chain_lengths(child)}

    lengths = chain_lengths(0)
    require(lengths == {4, 5}, "maximal chain lengths")
    # Explicit internally disjoint paths certify a K3,3 subdivision in the
    # undirected Hasse graph. Directions are irrelevant to this witness.
    left, right = (1, 2, 8), (3, 4, 5)
    paths = {(a, b): [a, b] for a in left for b in right}
    paths[2, 3] = [2, 6, 7, 3]
    paths[8, 3] = [8, 9, 3]
    undirected = {frozenset(edge) for edge in COVERS}
    interiors: set[int] = set()
    branch_vertices = set(left + right)
    for (a, b), path in paths.items():
        require(path[0] == a and path[-1] == b and len(path) == len(set(path)),
                "invalid subdivision path")
        require(all(frozenset(edge) in undirected for edge in zip(path, path[1:])),
                "subdivision uses absent edge")
        inner = set(path[1:-1])
        require(not inner & (branch_vertices | interiors), "intersecting subdivision paths")
        interiors.update(inner)

    print(json.dumps({
        "status": "PASS", "scope": "finite Python computation; not Lean proof",
        "nodes": len(NODES), "covers": len(COVERS), "subsets_examined": 1 << len(NODES),
        "greatest_element": 11, "width": 4, "maximum_antichains": [[3, 4, 5, 6]],
        "antichains_by_cardinality": counts,
        "minimal_upper_bounds_1_2": minimal_upper(1, 2),
        "minimal_upper_bounds_4_5": minimal_upper(4, 5),
        "join_9_10": 11, "maximal_lower_bounds_9_10": maximal_lower(9, 10),
        "meet_9_10_exists": False, "maximal_chain_edge_lengths": sorted(lengths),
        "graded": False, "k33_subdivision_paths": list(paths.values()),
    }, indent=2))


if __name__ == "__main__":
    main()

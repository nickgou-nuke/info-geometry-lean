#!/usr/bin/env python3
"""Exactly enumerate the supplied 12-vertex poset, without interpreting its labels.

This program uses only the Python standard library. It prints deterministic
JSON after checking the stated finite invariants with assertions. Nonplanarity
is certified by explicit internally vertex-disjoint paths forming a K3,3
subdivision in the underlying UNDIRECTED cover graph, not by directed paths
or a numerical planarity heuristic.

Run without Python's -O option so the assertions remain enabled.
"""

from collections import Counter
from itertools import combinations, product
import json


VERTICES = tuple(range(12))
COVER_EDGES = frozenset(
    {
        (0, 1), (0, 2),
        (1, 3), (1, 4), (1, 5),
        (2, 4), (2, 5), (2, 6),
        (3, 7), (3, 9),
        (4, 8), (4, 10),
        (5, 7), (5, 8),
        (6, 7), (7, 10), (8, 9),
        (9, 11), (10, 11),
    }
)


def audit():
    """Return the checked finite facts and their explicit certificates."""
    if not __debug__:
        raise RuntimeError("Run without -O: assertions are part of this verification.")
    vertex_set = set(VERTICES)
    assert len(VERTICES) == 12
    assert len(COVER_EDGES) == 19
    assert all(u in vertex_set and v in vertex_set for u, v in COVER_EDGES)

    # Boolean Floyd-Warshall computes the strict transitive closure exactly.
    reachable = [[False for _ in VERTICES] for _ in VERTICES]
    for u, v in COVER_EDGES:
        reachable[u][v] = True
    for intermediate in VERTICES:
        for u in VERTICES:
            for v in VERTICES:
                reachable[u][v] = reachable[u][v] or (
                    reachable[u][intermediate] and reachable[intermediate][v]
                )
    strict_order = {
        (u, v) for u, v in product(VERTICES, repeat=2) if reachable[u][v]
    }
    assert all((u, u) not in strict_order for u in VERTICES)
    assert len(strict_order) == 49
    assert COVER_EDGES <= strict_order
    assert all(
        (u, w) in strict_order
        for u, v in strict_order
        for v_again, w in strict_order
        if v == v_again
    )

    def leq(u, v):
        return u == v or (u, v) in strict_order

    reflexive_order = strict_order | {(u, u) for u in VERTICES}
    assert len(reflexive_order) == 61
    assert all(not leq(v, u) for u, v in strict_order)
    bottoms = [u for u in VERTICES if all(leq(u, v) for v in VERTICES)]
    tops = [u for u in VERTICES if all(leq(v, u) for v in VERTICES)]
    assert bottoms == [0]
    assert tops == [11]

    transitive_reduction = {
        (u, v)
        for u, v in strict_order
        if not any((u, w) in strict_order and (w, v) in strict_order for w in VERTICES)
    }
    assert transitive_reduction == COVER_EDGES

    successors = {
        u: tuple(sorted(v for source, v in COVER_EDGES if source == u))
        for u in VERTICES
    }
    predecessors = {
        v: tuple(sorted(u for u, target in COVER_EDGES if target == v))
        for v in VERTICES
    }
    remaining_indegrees = {v: len(predecessors[v]) for v in VERTICES}
    ready = sorted(v for v in VERTICES if remaining_indegrees[v] == 0)
    topological_order = []
    while ready:
        u = ready.pop(0)
        topological_order.append(u)
        for v in successors[u]:
            remaining_indegrees[v] -= 1
            if remaining_indegrees[v] == 0:
                ready.append(v)
                ready.sort()
    assert len(topological_order) == len(VERTICES)

    heights = {}
    for v in topological_order:
        heights[v] = max((heights[u] + 1 for u in predecessors[v]), default=0)
    expected_heights = (0, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5)
    assert tuple(heights[v] for v in VERTICES) == expected_heights
    assert all(heights[u] < heights[v] for u, v in strict_order)
    cover_height_increments = Counter(heights[v] - heights[u] for u, v in COVER_EDGES)
    assert cover_height_increments == Counter({1: 17, 2: 2})
    jump_edges = sorted((u, v) for u, v in COVER_EDGES if heights[v] - heights[u] == 2)
    assert jump_edges == [(3, 9), (4, 10)]

    def saturated_paths_from(path):
        last = path[-1]
        if last == 11:
            yield path
            return
        for successor in successors[last]:
            yield from saturated_paths_from(path + (successor,))

    saturated_bottom_top_paths = sorted(saturated_paths_from((0,)))
    saturated_chain_lengths = sorted({len(path) - 1 for path in saturated_bottom_top_paths})
    short_chain = (0, 1, 3, 9, 11)
    long_chain = (0, 1, 3, 7, 10, 11)
    assert len(saturated_bottom_top_paths) == 11
    assert saturated_chain_lengths == [4, 5]
    assert short_chain in saturated_bottom_top_paths
    assert long_chain in saturated_bottom_top_paths
    assert len(short_chain) != len(long_chain)
    # Two saturated chains in the same interval of unequal length prohibit
    # a rank function increasing by one on every cover.
    is_graded = len(saturated_chain_lengths) == 1
    assert not is_graded

    def is_antichain(nodes):
        return all(not leq(u, v) and not leq(v, u) for u, v in combinations(nodes, 2))

    antichains = [
        nodes
        for size in range(len(VERTICES) + 1)
        for nodes in combinations(VERTICES, size)
        if is_antichain(nodes)
    ]
    antichain_counts = Counter(map(len, antichains))
    assert antichain_counts == Counter({0: 1, 1: 12, 2: 17, 3: 5, 4: 1})
    width = max(map(len, antichains))
    maximum_antichains = [nodes for nodes in antichains if len(nodes) == width]
    assert width == 4
    assert maximum_antichains == [(3, 4, 5, 6)]
    triple_antichains = [nodes for nodes in antichains if len(nodes) == 3]
    assert triple_antichains == [
        (3, 4, 5), (3, 4, 6), (3, 5, 6), (3, 6, 8), (4, 5, 6)
    ]
    incomparable_pairs = [nodes for nodes in antichains if len(nodes) == 2]
    assert len(incomparable_pairs) == 17

    chain_cover = [(0, 1, 3, 9, 11), (2, 6, 7, 10), (4, 8), (5,)]
    chain_cover_vertices = [v for chain in chain_cover for v in chain]
    assert len(chain_cover) == 4
    assert len(chain_cover_vertices) == len(set(chain_cover_vertices))
    assert set(chain_cover_vertices) == vertex_set
    assert all(
        (u, v) in strict_order
        for chain in chain_cover
        for u, v in combinations(chain, 2)
    )

    def minimal_upper_bounds(u, v):
        candidates = [w for w in VERTICES if leq(u, w) and leq(v, w)]
        return [
            w for w in candidates
            if not any(other != w and leq(other, w) for other in candidates)
        ]

    def maximal_lower_bounds(u, v):
        candidates = [w for w in VERTICES if leq(w, u) and leq(w, v)]
        return [
            w for w in candidates
            if not any(other != w and leq(w, other) for other in candidates)
        ]

    assert minimal_upper_bounds(1, 2) == [4, 5]
    assert minimal_upper_bounds(4, 5) == [8, 10]
    assert minimal_upper_bounds(9, 10) == [11]
    assert maximal_lower_bounds(9, 10) == [3, 4, 5]
    missing_joins = [
        (u, v, minimal_upper_bounds(u, v))
        for u, v in combinations(VERTICES, 2)
        if len(minimal_upper_bounds(u, v)) != 1
    ]
    missing_meets = [
        (u, v, maximal_lower_bounds(u, v))
        for u, v in combinations(VERTICES, 2)
        if len(maximal_lower_bounds(u, v)) != 1
    ]
    assert missing_joins == [
        (1, 2, [4, 5]), (2, 3, [7, 9]), (3, 4, [9, 10]),
        (3, 5, [7, 9]), (4, 5, [8, 10]),
    ]
    assert missing_meets == [
        (4, 5, [1, 2]), (4, 7, [1, 2]), (7, 9, [3, 5]),
        (8, 10, [4, 5]), (9, 10, [3, 4, 5]),
    ]
    assert all(minimal_upper_bounds(v, v) == [v] for v in VERTICES)
    assert all(maximal_lower_bounds(v, v) == [v] for v in VERTICES)
    is_lattice = not missing_joins and not missing_meets
    assert not is_lattice

    # An explicit topological K3,3 certificate in the undirected cover graph.
    undirected_edges = {tuple(sorted(edge)) for edge in COVER_EDGES}
    left_branches = (1, 2, 9)
    right_branches = (3, 4, 5)
    branch_vertices = set(left_branches) | set(right_branches)
    assert set(left_branches).isdisjoint(right_branches)
    subdivision_paths = {
        (1, 3): (1, 3),
        (1, 4): (1, 4),
        (1, 5): (1, 5),
        (2, 3): (2, 6, 7, 3),
        (2, 4): (2, 4),
        (2, 5): (2, 5),
        (9, 3): (9, 3),
        (9, 4): (9, 11, 10, 4),
        (9, 5): (9, 8, 5),
    }
    assert set(subdivision_paths) == set(product(left_branches, right_branches))
    internal_vertices = []
    subdivision_edge_list = []
    for (left, right), path in sorted(subdivision_paths.items()):
        assert path[0] == left and path[-1] == right
        assert len(path) >= 2
        assert len(path) == len(set(path))
        assert set(path) <= vertex_set
        assert branch_vertices.isdisjoint(path[1:-1])
        internal_vertices.extend(path[1:-1])
        for u, v in zip(path, path[1:]):
            edge = tuple(sorted((u, v)))
            assert edge in undirected_edges
            subdivision_edge_list.append(edge)
    assert len(internal_vertices) == len(set(internal_vertices))
    assert set(internal_vertices) == {6, 7, 8, 10, 11}
    assert len(subdivision_edge_list) == len(set(subdivision_edge_list)) == 14
    subdivision_edges = set(subdivision_edge_list)
    subdivision_vertices = branch_vertices | set(internal_vertices)
    assert len(subdivision_vertices) == 11
    subdivision_degrees = Counter(v for edge in subdivision_edges for v in edge)
    assert all(subdivision_degrees[v] == 3 for v in branch_vertices)
    assert all(subdivision_degrees[v] == 2 for v in internal_vertices)

    # Also construct disjoint connected branch sets for a K3,3 minor by
    # assigning each path's internal vertices to its left endpoint.
    minor_branch_sets = {v: {v} for v in branch_vertices}
    for (left, _), path in subdivision_paths.items():
        minor_branch_sets[left].update(path[1:-1])
    assert all(minor_branch_sets[v] for v in branch_vertices)
    assert all(
        minor_branch_sets[u].isdisjoint(minor_branch_sets[v])
        for u, v in combinations(sorted(branch_vertices), 2)
    )

    def is_connected(nodes):
        reached = {min(nodes)}
        frontier = list(reached)
        while frontier:
            u = frontier.pop()
            for v in sorted(nodes - reached):
                if tuple(sorted((u, v))) in undirected_edges:
                    reached.add(v)
                    frontier.append(v)
        return reached == nodes

    assert all(is_connected(nodes) for nodes in minor_branch_sets.values())
    assert all(
        any(
            tuple(sorted((u, v))) in undirected_edges
            for u in minor_branch_sets[left]
            for v in minor_branch_sets[right]
        )
        for left, right in product(left_branches, right_branches)
    )

    return {
        "status": "all_assertions_passed",
        "verification": "exact finite enumeration and explicit graph certificates",
        "vertices": list(VERTICES),
        "cover_edges": sorted(COVER_EDGES),
        "cover_edge_count": len(COVER_EDGES),
        "acyclic": True,
        "strict_closure": sorted(strict_order),
        "strict_closure_count": len(strict_order),
        "reflexive_closure_count": len(reflexive_order),
        "transitive_reduction_equals_input_edges": transitive_reduction == COVER_EDGES,
        "unique_bottom": bottoms[0],
        "unique_top": tops[0],
        "longest_path_height": [heights[v] for v in VERTICES],
        "height_increments_on_covers": dict(sorted(cover_height_increments.items())),
        "height_two_jump_edges": jump_edges,
        "height_is_rank_function": all(heights[v] - heights[u] == 1 for u, v in COVER_EDGES),
        "is_graded": is_graded,
        "saturated_bottom_top_chains": saturated_bottom_top_paths,
        "saturated_bottom_top_chain_lengths": saturated_chain_lengths,
        "unequal_length_saturated_chain_certificate": [short_chain, long_chain],
        "antichain_counts_by_size": dict(sorted(antichain_counts.items())),
        "width": width,
        "maximum_antichains": maximum_antichains,
        "triple_antichains": triple_antichains,
        "incomparable_pairs": incomparable_pairs,
        "four_chain_cover": chain_cover,
        "is_lattice": is_lattice,
        "missing_joins": [
            {"pair": [u, v], "minimal_upper_bounds": bounds}
            for u, v, bounds in missing_joins
        ],
        "missing_meets": [
            {"pair": [u, v], "maximal_lower_bounds": bounds}
            for u, v, bounds in missing_meets
        ],
        "join_of_9_and_10": minimal_upper_bounds(9, 10)[0],
        "maximal_lower_bounds_of_9_and_10": maximal_lower_bounds(9, 10),
        "underlying_undirected_cover_graph_nonplanarity_certificate": {
            "type": "K3,3 subdivision",
            "left_branch_vertices": left_branches,
            "right_branch_vertices": right_branches,
            "paths": [
                {"endpoints": pair, "path": path, "internal_vertices": path[1:-1]}
                for pair, path in sorted(subdivision_paths.items())
            ],
            "internally_vertex_disjoint": True,
            "subdivision_edges": sorted(subdivision_edges),
            "subdivision_vertex_count": len(subdivision_vertices),
            "subdivision_edge_count": len(subdivision_edges),
            "k33_minor_branch_sets": {
                str(v): sorted(minor_branch_sets[v]) for v in sorted(branch_vertices)
            },
        },
    }


if __name__ == "__main__":
    print(json.dumps(audit(), indent=2, sort_keys=True))

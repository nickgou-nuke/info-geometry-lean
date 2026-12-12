#!/usr/bin/env python3
"""An exactly solvable pairing benchmark with protected basis labels.

One species occupies two of twelve time-reversed pair slots at equal
single-particle energy (set to zero). Each slot is empty or doubly occupied.
The uniform ground state has seniority zero. The interaction is
H/G = -sum_{i,j} P_i† P_j with G > 0 and P_i† = a_{2i}† a_{2i+1}†.
The fermion occupation mask and the Golay address are separate 24-bit
representations. Only the first defines the ordering of fermion operators.
"""

from collections import Counter
from itertools import combinations
import json

if __package__:
    from . import engram_golay as polynomial
    from . import engram_systematic as code
else:
    import engram_golay as polynomial
    import engram_systematic as code


SLOTS = range(12)
BASIS = tuple((1 << i) | (1 << j) for i, j in combinations(SLOTS, 2))


def occupation(u):
    """Expand each occupied slot to two adjacent fermion modes."""
    return sum(3 << (2 * i) for i in SLOTS if u & (1 << i))


def ladder(mask, mode, create):
    """Apply one CAR generator in ascending mode order, or return zero."""
    bit = 1 << mode
    if bool(mask & bit) == create:
        return None
    sign = -1 if (mask & (bit - 1)).bit_count() % 2 else 1
    return mask ^ bit, sign


def pair_term(mask, dst, src):
    """Apply P_dst† P_src right to left, retaining all four Koszul signs."""
    sign = 1
    for mode, create in ((2 * src, False), (2 * src + 1, False),
                         (2 * dst + 1, True), (2 * dst, True)):
        result = ladder(mask, mode, create)
        if result is None:
            return None
        mask, factor = result
        sign *= factor
    return mask, sign


def hamiltonian():
    """Sparse columns of H/G, constructed from fermion operators."""
    labels = {occupation(u): u for u in BASIS}
    h = {}
    for mask, u in labels.items():
        column = Counter()
        for src in SLOTS:
            for dst in SLOTS:
                result = pair_term(mask, dst, src)
                if result is not None:
                    out, sign = result
                    column[labels[out]] -= sign
        h[u] = dict(column)
    return h


def spectrum(h):
    """Certify the spectrum with two small integer Gram matrices.

    B has one column per occupied pair of slots, with ones in those two
    rows. BBᵀ = 10I + J has eigenvalues 22 on constants and 10 on their
    orthogonal complement. BᵀB has the same nonzero spectrum. Its remaining
    66 - 12 modes are null. The constant vector in the 66-state sector
    attains the lowest energy for positive G.
    """
    rows = [{u for u in BASIS if u & (1 << i)} for i in SLOTS]
    for i, r in enumerate(rows):
        for j, s in enumerate(rows):
            if len(r & s) != 10 * (i == j) + 1:
                raise ArithmeticError("incorrect incidence Gram matrix")
    for u in BASIS:
        for v in BASIS:
            if h[u].get(v, 0) != -(u & v).bit_count():
                raise ArithmeticError("CAR matrix disagrees with -BᵀB")
        if sum(h[u].values()) != -22:
            raise ArithmeticError("uniform eigenvector failed")
    return [{"energy_over_G": e, "multiplicity": m}
            for e, m in [(-22, 1), (-10, 11), (0, 54)]]


def transported(h, addr):
    """Update data and parity bits together for each legitimate pair hop."""
    result = {}
    for u, col in h.items():
        result[addr[u]] = {addr[u] ^ code.encode(u ^ v): a for v, a in col.items()}
    return result


def report():
    h = hamiltonian()
    levels = spectrum(h)
    addr = {u: code.encode(u) for u in BASIS}
    encoded = transported(h, addr)
    if len(encoded) != len(BASIS) or any(
        encoded[addr[u]] != {addr[v]: a for v, a in h[u].items()} for u in BASIS
    ):
        raise ArithmeticError("transport changed a matrix element")

    # For the canonical Leech lifts 2c/√8, squared distance is d_H/2.
    # Measure the disagreement between minimal lattice edges and pair hops.
    hop_dist = Counter()
    spurious = 0
    for u, v in combinations(BASIS, 2):
        distance = (addr[u] ^ addr[v]).bit_count()
        if h[u].get(v):
            hop_dist[distance] += 1
        elif distance == 8:
            spurious += 1
    repaired = 0
    for weight in range(4):
        for error in polynomial.error_masks(weight):
            for u, word in addr.items():
                damaged = word ^ error
                if weight == 1 and damaged in encoded:
                    raise ArithmeticError("single address flip stayed in the sector")
                if code.decode(damaged) != u:
                    raise ArithmeticError("wrong basis label after decoding")
                repaired += 1

    # Z on systematic coordinate 0 reverses the relative phase of this
    # equal-amplitude two-state superposition. Both labels stay unchanged.
    u, v = 0b011, 0b110
    relative = (-1) ** ((addr[u] ^ addr[v]) & 1)
    diagonal = h[u][u] + h[v][v]
    cross = h[u][v] + h[v][u]
    return {
        "sector_dimension": len(BASIS),
        "spectrum": levels,
        "undirected_pair_hops_by_address_distance": dict(hop_dist),
        "pair_hops_missing_from_minimal_Leech_edges": sum(hop_dist.values()) - hop_dist[8],
        "minimal_Leech_edges_without_pair_hop": spurious,
        "single_bit_hops_inside_sector": 0,
        "decoded_label_error_combinations_through_weight_3": repaired,
        "example": {"pair_mask": u, "occupation": hex(occupation(u)),
                    "address": hex(addr[u]), "received": hex(addr[u] ^ 7),
                    "decoded": code.decode(addr[u] ^ 7)},
        "phase_example": {"pair_masks": [u, v],
                          "mean_energy_over_G_before_Z0": (diagonal + cross) / 2,
                          "mean_energy_over_G_after_Z0": (diagonal + relative * cross) / 2},
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))

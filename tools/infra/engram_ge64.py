"""A basis-size and transport experiment for N = Z = 32 above a 56Ni core.

Both species have four valence fermions. Keep only configurations containing
complete like-particle time-reversed pairs. Leave out single-particle
splittings and proton-neutron interactions to get an exact test spectrum.
The Hamiltonian here has no fitted isotope-specific matrix elements.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import json
from math import comb

if __package__:
    from . import engram_pair_walk as pair, engram_systematic as code
else:
    import engram_pair_walk as pair, engram_systematic as code

ORBIT_MULTIPLICITIES = {"p3/2": 4, "f5/2": 6, "p1/2": 2, "g9/2": 10}
NMODES = sum(ORBIT_MULTIPLICITIES.values())
NSLOTS = NMODES // 2
FERMIONS = 32 - 28
NPAIR = FERMIONS // 2
S = tuple(sum(1 << i for i in t) for t in combinations(range(NSLOTS), NPAIR))
BASIS = tuple(product(S, repeat=2))
RANK = {s: i for i, s in enumerate(BASIS)}
ADDR = tuple(code.encode(i) for i in range(len(BASIS)))


@lru_cache(None)
def terms(u):
    """One-species CAR transfers, in units of positive G."""
    physical = {pair.occupation(v): v for v in S}
    out = Counter()
    for src, dst in product(range(NSLOTS), repeat=2):
        term = pair.pair_term(pair.occupation(u), dst, src)
        if term is not None:
            mask, sign = term
            out[physical[mask]] -= sign
    assert all(out[v] == -(u & v).bit_count() for v in S)
    return out


def column(u, v):
    """Kronecker sum H_p ⊗ I + I ⊗ H_n on pairs of masks."""
    out = Counter()
    for key, a in terms(u).items():
        out[RANK[key, v]] += a
    for key, a in terms(v).items():
        out[RANK[u, key]] += a
    return out


def spectrum():
    rows = [{u for u in S if (u >> i) & 1} for i in range(NSLOTS)]
    assert all(len(r & t) == 1 + 9 * (i == j)
               for i, r in enumerate(rows) for j, t in enumerate(rows))
    # Incidence B obeys BBᵀ=9I+J. The nonzero eigenvalues of BᵀB coincide.
    one_species = {-20: 1, -9: 10, 0: 44}
    levels = Counter()
    for (x, mx), (y, my) in product(one_species.items(), repeat=2):
        levels[x + y] += mx * my
    assert sum(levels.values()) == len(BASIS)
    return dict(sorted(levels.items()))


def report():
    assert len(S) == 55 and len(BASIS) == len(set(ADDR)) == 3025
    assert all(code.decode(w) == k for k, w in enumerate(ADDR))
    hops = Counter()
    columns = [column(*state) for state in BASIS]
    for k, col in enumerate(columns):
        assert col[k] == -4 and len(col) == 37 and sum(col.values()) == -40
        for j, entry in col.items():
            assert columns[j][k] == entry and (k == j or entry == -1)
            assert ADDR[k] ^ code.encode(k ^ j) == ADDR[j]
            if k < j:
                hops[(ADDR[k] ^ ADDR[j]).bit_count()] += 1
    assert sum(hops.values()) == len(BASIS) * 36 // 2
    minimal = sum((u ^ v).bit_count() == 8 for u, v in combinations(ADDR, 2))
    # Compare every nearest edge in the dense rank representation.
    assert 0 < hops[8] < min(minimal, sum(hops.values()))
    unrestricted = comb(NMODES, FERMIONS) ** 2
    return {
        'orbits_per_species': ORBIT_MULTIPLICITIES,
        'slots_per_species': NSLOTS,
        'valence_particles_per_species': FERMIONS,
        'unrestricted_count_before_symmetry_selection': unrestricted,
        'bits_for_unrestricted_rank': (unrestricted - 1).bit_length(),
        'paired_basis_count': len(BASIS),
        'bits_for_paired_rank': (len(BASIS) - 1).bit_length(),
        'one_G24_frame_unused_payloads': 4096 - len(BASIS),
        'hops_per_state': 36,
        'directed_including_diagonal': sum(map(len, columns)),
        'physical_edges_by_address_distance': dict(sorted(hops.items())),
        'physical_edges': sum(hops.values()),
        'physical_edges_missing_from_minimal_lifts': sum(hops.values()) - hops[8],
        'minimal_lift_edges_without_physical_hop': minimal - hops[8],
        'spectrum_E_over_G_multiplicities': spectrum(),
    }


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    print(json.dumps(report(), indent=2))

#!/usr/bin/env python3
"""Real signed Pauli branches of the punctured Golay CSS code.

Simulate 22 ideal check signs, Z checks first. Each check bank uses the
same 11 by 23 matrix [Pᵀ | I] for the systematic code [I | P]. The input
to the decoder consists solely of those signs. A branch uses Z(z) X(x),
so a joint error on one site represents Y up to an overall phase.
"""

from itertools import combinations, product
import json
from operator import index

if __package__:
    from . import engram_systematic as code
else:
    import engram_systematic as code


CHECKS = tuple((1 << j) | sum(((row >> j) & 1) << i for i, row in enumerate(code.G))
               for j in range(12, 23))
ROW = code.legacy.GENERATOR  # cyclicGolayWord (basisMessage 0), odd weight seven


def phase(z, w):
    return -1 if (z & w).bit_count() & 1 else 1


def signs(x, z):
    """Simulate check eigenvalues for a branch with known error masks."""
    x, z = index(x), index(z)
    if not (0 <= x < 1 << 23 and 0 <= z < 1 << 23):
        raise ValueError("expected two 23-bit masks")
    return tuple(phase(h, axis) for axis in (x, z) for h in CHECKS)


def decode(readings):
    """Infer a candidate on at most three sites, or reject the syndrome.

    Larger errors can share a syndrome with a short candidate.
    """
    values = tuple(readings)
    if len(values) != 22 or any(s not in (-1, 1) for s in values):
        raise ValueError("expected 22 signs in {+1, -1}")
    table = code.leaders(23)
    x, z = (table[sum((s == -1) << i for i, s in enumerate(bank))]
            for bank in (values[:11], values[11:]))
    if x is None or z is None:
        raise ArithmeticError("incomplete perfect-code table")
    return (x, z) if (x | z).bit_count() <= 3 else None


def css(even, odd):
    """Unnormalized real amplitudes, with implicit zeros off the code."""
    return {w: (even, odd)[w.bit_count() & 1]
            for w in (code.encode23(u) for u in range(4096))}


def act(x, z, state):
    """Forward signed permutation, with the sign evaluated at the output."""
    return {w ^ x: phase(z, w ^ x) * a for w, a in state.items()}


def recover(readings, received):
    """Apply the inverse signed permutation to the whole received branch."""
    candidate = decode(readings)
    if candidate is None:
        return None
    x, z = candidate
    return {w ^ x: phase(z, w) * a for w, a in received.items()}


def errors(k):
    """Use each of X, Z, or joint XZ independently on k distinct sites."""
    for support in combinations(range(23), k):
        for labels in product((1, 2, 3), repeat=k):
            yield tuple(sum(1 << i for i, label in zip(support, labels) if label & axis)
                        for axis in (1, 2))


def report():
    counts = []
    for k in range(4):
        count = 0
        for p in errors(k):
            if decode(signs(*p)) != p:
                raise ArithmeticError("incorrect short-error recovery")
            count += 1
        counts.append(count)
    state = css(3, -4)
    p = (0b011, 0b110)  # X at 0, both at 1, Z at 2
    readings = signs(*p)
    restored = recover(readings, act(*p, state))
    if restored != state:
        raise ArithmeticError("signed branch recovery failed")
    return {
        "correct_by_site_count": counts,
        "total_correct": sum(counts),
        "example": {"masks": p, "signs": readings, "candidate": decode(readings),
                    "restored_amplitudes": [restored[0], restored[ROW]],
                    "coefficients_compared": len(restored)},
        "four_sites_rejected": decode(signs(3, 12)) is None,
        "four_X_sites_miscorrection": decode(signs(0x35, 0)),
    }


if __name__ == "__main__":
    print(json.dumps(report(), indent=2, sort_keys=True))

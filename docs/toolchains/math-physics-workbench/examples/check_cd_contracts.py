#!/usr/bin/env python3
"""Exact rational counterexamples for the Cayley–Dickson intake review.

This program evaluates specific finite inputs. It does not execute Lean, prove
universal identities, certify the uploaded proof, or inspect a live database.
Run with Python 3.11+; JSON output is deterministic and uses exact fractions.
"""

from __future__ import annotations

from fractions import Fraction
import json


def matrix(rows):
    return tuple(tuple(Fraction(x) for x in row) for row in rows)


def add(a, b):
    return tuple(tuple(x + y for x, y in zip(r, s)) for r, s in zip(a, b))


def neg(a):
    return tuple(tuple(-x for x in row) for row in a)


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    return tuple(
        tuple(sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0])))
        for i in range(len(a))
    )


def star(a):
    return tuple(zip(*a))


def scale(c, a):
    return tuple(tuple(Fraction(c) * x for x in row) for row in a)


ZERO = matrix([[0, 0], [0, 0]])
ONE = matrix([[1, 0], [0, 1]])
E11 = matrix([[1, 0], [0, 0]])
E12 = matrix([[0, 1], [0, 0]])
E21 = star(E12)
SWAP = matrix([[0, 1], [1, 0]])
OMEGA = matrix([[1, 0], [0, -1]])
ELL = (ZERO, ONE)


def native_product(omega, x, y):
    p, q = x
    r, s = y
    return add(mul(p, r), mul(omega, mul(s, star(q)))), add(mul(star(p), s), mul(r, q))


def sandwich_product(omega, x, y):
    p, q = x
    r, s = y
    return add(mul(p, r), mul(mul(star(s), omega), q)), add(mul(s, p), mul(q, star(r)))


def change_coordinates(x):
    return x[0], star(x[1])


def pair_sub(x, y):
    return sub(x[0], y[0]), sub(x[1], y[1])


def left_lift(u, x):
    return x[0], mul(u, x[1])


def raw_chiral(g, h, g_inverse, x):
    return mul(mul(g, x[0]), g_inverse), mul(mul(h, x[1]), g_inverse)


def encode(value):
    if isinstance(value, Fraction):
        return str(value.numerator) if value.denominator == 1 else str(value)
    if isinstance(value, (tuple, list)):
        return [encode(x) for x in value]
    if isinstance(value, dict):
        return {key: encode(item) for key, item in value.items()}
    return value


def evaluate():
    if not __debug__:
        raise RuntimeError("Run without -O or PYTHONOPTIMIZE; assertions are required for this evidence.")
    checks = []

    # Plain coordinate identification reverses the star orientation on p*ell.
    native = native_product(ONE, (E12, ZERO), ELL)
    candidate = sandwich_product(ONE, (E12, ZERO), ELL)
    assert native == (ZERO, E21)
    assert candidate == (ZERO, E12)
    checks.append({"id": "different_crossing_conventions", "native": native,
                   "candidate": candidate, "equal": False})

    # T(p,q)=(p,q*) has the native-minus-transported defect [omega,s*]q.
    x, y = (ZERO, ONE), (ZERO, E12)
    defect = pair_sub(native_product(OMEGA, change_coordinates(x), change_coordinates(y)),
                      change_coordinates(sandwich_product(OMEGA, x, y)))
    assert defect == (scale(-2, E21), ZERO)
    checks.append({"id": "noncentral_coordinate_transport_defect",
                   "omega": OMEGA, "x": x, "y": y, "defect": defect})

    # A Krein-unitary left lift for the sandwich convention fails on native cdMul.
    x, y = (E11, ZERO), ELL
    assert mul(mul(star(SWAP), ONE), SWAP) == ONE
    native_defect = pair_sub(native_product(ONE, left_lift(SWAP, x), left_lift(SWAP, y)),
                             left_lift(SWAP, native_product(ONE, x, y)))
    candidate_defect = pair_sub(sandwich_product(ONE, left_lift(SWAP, x), left_lift(SWAP, y)),
                                left_lift(SWAP, sandwich_product(ONE, x, y)))
    assert native_defect == (ZERO, sub(E12, E21))
    assert candidate_defect == (ZERO, ZERO)
    checks.append({"id": "left_lift_does_not_transfer_to_native_product",
                   "u": SWAP, "x": x, "y": y,
                   "native_defect": native_defect, "candidate_defect": candidate_defect})

    # The unitarity conditions are sufficient, not necessary for all chiral pairs.
    g = h = scale(2, ONE)
    g_inverse = scale(Fraction(1, 2), ONE)
    assert mul(g, g_inverse) == ONE
    x = (matrix([[1, 2], [3, 4]]), matrix([[5, 6], [7, 8]]))
    image = raw_chiral(g, h, g_inverse, x)
    assert image == x
    assert mul(star(g), g) == scale(4, ONE) != ONE
    checks.append({"id": "central_chiral_scaling_is_identity",
                   "g": g, "h": h, "g_inverse": g_inverse,
                   "x": x, "image": image, "g_star_g": mul(star(g), g),
                   "note": "The displayed scalar cancellation works for every pair; this run evaluates the recorded input."})

    # Determinant-one congruence need not preserve the multiplicative identity.
    g = matrix([[2, 0], [0, Fraction(1, 2)]])
    g_inverse = matrix([[Fraction(1, 2), 0], [0, 2]])
    assert g[0][0] * g[1][1] - g[0][1] * g[1][0] == 1
    congruence_image = mul(mul(g, ONE), star(g))
    similarity_image = mul(mul(g, ONE), g_inverse)
    assert congruence_image == matrix([[4, 0], [0, Fraction(1, 4)]]) != ONE
    assert similarity_image == ONE
    checks.append({"id": "sl2_congruence_is_not_unital_similarity",
                   "g": g, "identity": ONE,
                   "congruence_image": congruence_image, "similarity_image": similarity_image})

    # The sandwich product retains the noncommutative associator obstruction.
    x, y = (E12, ZERO), (E21, ZERO)
    associator = pair_sub(sandwich_product(ONE, sandwich_product(ONE, x, y), ELL),
                          sandwich_product(ONE, x, sandwich_product(ONE, y, ELL)))
    assert associator == (ZERO, OMEGA)
    checks.append({"id": "sandwich_nonassociative_witness", "x": x, "y": y,
                   "z": ELL, "associator": associator})

    return encode({"schema": "math_physics.finite_contract_evidence.v1",
                   "authority": "exact_rational_evaluation",
                   "carrier": "2x2 rational matrices, transpose involution",
                   "source_revision": "e2aa23c786c63c8992e8936346ed5f7782e4e164",
                   "source_blob": "1ee205ae4ddb2963c1163b2668939c3223f8ddee",
                   "candidate_sha256": "ef97a124cb07dee6434d8f0277ff4c00feedfdd981f45a239b296eb7b706e831",
                   "lean_compiled": False, "axioms_checked": False,
                   "all_recorded_equalities_checked": True, "checks": checks})


if __name__ == "__main__":
    print(json.dumps(evaluate(), indent=2, sort_keys=True))

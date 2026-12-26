#!/usr/bin/env python3
"""Exact arithmetic verification for the Cyclic Spectral Scheme synthesis,
5×5 Jordan–Drazin model, 2×2 Peirce curvature, Section 9 Chern–Weil traces,
and Klein–Pin determinant parity."""

from fractions import Fraction as F


def zeros(n, m=None):
    return [[F(0)] * (n if m is None else m) for _ in range(n)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def elem(n, i, j):
    a = zeros(n)
    a[i][j] = F(1)
    return a


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def matpow(a, k):
    res = eye(len(a))
    for _ in range(k):
        res = matmul(res, a)
    return res


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def neg(a):
    return [[-x for x in r] for r in a]


def sub(a, b):
    return add(a, neg(b))


def smul(c, a):
    return [[c * x for x in r] for r in a]


def prod(*mats):
    x = mats[0]
    for y in mats[1:]:
        x = matmul(x, y)
    return x


def comm(a, b):
    return sub(matmul(a, b), matmul(b, a))


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def order(w, nmat):
    a = w
    r = 0
    while a != zeros(len(a)):
        a = matmul(a, nmat)
        r += 1
        assert r <= len(nmat)
    return r


def main():
    # 1. Exact 5x5 Jordan-Drazin model
    n = 5
    N = add(elem(n, 0, 1), elem(n, 1, 2))
    W = elem(n, 2, 0)
    E22 = elem(n, 2, 2)
    assert order(eye(n), N) == 3
    assert order(W, N) == 3
    assert order(E22, N) == 1
    assert matmul(W, N) != matmul(N, W)

    X = [W, matmul(W, N), prod(W, N, N)]
    assert X == [elem(n, 2, j) for j in range(3)]

    # Exact BKM Gram matrix for uniform density rho = (1/5) I_5: K = (1/5) I_3
    K = [
        [F(sum(a * b for row, col in zip(x, y) for a, b in zip(row, col)), 5) for y in X]
        for x in X
    ]
    assert K == [[F(int(i == j), 5) for j in range(3)] for i in range(3)]

    # Chiral reflection Gamma = diag(1, -1, 1, 1, -1): Gamma N Gamma = -N, Gamma W Gamma = W
    G = [[F(int(i == j) * ([1, -1, 1, 1, -1][i])) for j in range(5)] for i in range(5)]
    assert matmul(G, G) == eye(5)
    assert prod(G, N, G) == neg(N)
    assert prod(G, W, G) == W
    assert [prod(G, x, G) for x in X] == [X[0], neg(X[1]), X[2]]

    # 2. Exact 2x2 Grassmannian projector curvature, Peirce identity & Chern-Weil traces
    P = [[F(1), F(0)], [F(0), F(0)]]
    Q = sub(eye(2), P)
    A = [[F(0), F(1)], [F(0), F(0)]]
    B = [[F(0), F(0)], [F(1), F(0)]]
    assert matmul(A, B) != matmul(B, A)

    d1P = comm(A, P)
    d2P = comm(B, P)
    C = prod(P, comm(d1P, d2P), P)
    assert C == sub(prod(P, B, Q, A, P), prod(P, A, Q, B, P))
    assert C == sub(comm(prod(P, A, P), prod(P, B, P)), prod(P, comm(A, B), P))
    assert C == [[F(-1), F(0)], [F(0), F(0)]]
    assert trace(C) == F(-1)

    # Section 9 Chern-Weil checks: gauge invariance, skew-symmetry (-1)^m, commuting vanishing
    U = [[F(2), F(1)], [F(1), F(1)]]
    U_inv = [[F(1), F(-1)], [F(-1), F(2)]]
    assert matmul(U, U_inv) == eye(2) and matmul(U_inv, U) == eye(2)
    P_conj = prod(U, P, U_inv)
    d1P_conj = prod(U, d1P, U_inv)
    d2P_conj = prod(U, d2P, U_inv)
    C_conj = prod(P_conj, comm(d1P_conj, d2P_conj), P_conj)
    C_swap = prod(P, comm(d2P, d1P), P)
    for m in range(1, 5):
        assert trace(matpow(C_conj, m)) == trace(matpow(C, m))
        assert trace(matpow(C, m)) == ((-1) ** m) * trace(matpow(C_swap, m))
    assert prod(P, comm(comm(P, P), d2P), P) == zeros(2)

    # 3. 3x3 ZMod 2 jumping strata witness (t = 0 -> order 1; t != 0 -> order 3)
    N3 = add(elem(3, 0, 1), elem(3, 1, 2))
    G3 = [[F(int(i == j) * ([1, -1, 1][i])) for j in range(3)] for i in range(3)]
    assert prod(G3, N3, G3) == neg(N3)
    for t_val, expected_ord in [(F(0), 1), (F(1), 3), (F(7, 3), 3)]:
        W3 = add(smul(t_val, elem(3, 2, 0)), elem(3, 2, 2))
        assert prod(G3, W3, G3) == W3
        assert order(W3, N3) == expected_ord
        assert order(W3, neg(N3)) == expected_ord

    # 4. Observable rank and Pin multiplier parity (both signs z = ±1, r = 1..20)
    for r in range(1, 21):
        ep = (r + 1) // 2
        om = r // 2
        assert ep + om == r and ep - om == r % 2
        for s in (-1, 1):
            assert F(s ** ep, s ** om) == F(s ** r)

    print("Drazin order 3; observed lengths 3 and 1.")
    print("Curvature seed basis: E20, E21, E22; exact BKM Gram = I3/5.")
    print("Chiral signs: +,-,+. Projector curvature & Chern-Weil traces: PASS.")
    print("ZMod 2 jumping strata (r=1 at t=0, r=3 at t!=0): PASS.")
    print("Pin determinant ratio parity, r=1..20 and z=+-1: PASS.")


if __name__ == "__main__":
    main()

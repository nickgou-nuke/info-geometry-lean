"""Exact integer checks of the finite model. Not a Lean verification."""
import itertools
from fractions import Fraction


def zero(n):
    return [[0] * n for _ in range(n)]


def e(n, i, j):
    a = zero(n)
    a[i][j] = 1
    return a


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def neg(a):
    return [[-x for x in r] for r in a]


def sub(a, b):
    return add(a, neg(b))


def mul(a, b):
    return [[sum(x * y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def diag(xs):
    return [[x if i == j else 0 for j in range(len(xs))] for i, x in enumerate(xs)]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def hs(a, b):
    return sum(x * y for r, s in zip(a, b) for x, y in zip(r, s))


def prod(*args):
    a = args[0]
    for b in args[1:]:
        a = mul(a, b)
    return a


n = 5
d = add(e(n, 0, 1), e(n, 3, 4))
delta = add(e(n, 1, 2), e(n, 4, 3))
D = add(d, delta)
G = add(e(n, 3, 4), e(n, 4, 3))
P = mul(D, G)
Q = sub(diag([1] * n), P)
N = mul(D, Q)
Gamma = diag([1, -1, 1, 1, -1])
A = e(n, 3, 0)
B = e(n, 2, 3)
Omega = sub(prod(Q, B, P, A, Q), prod(Q, A, P, B, Q))
Npow = diag([1] * n)
features = []
for _ in range(4):
    features.append(prod(Gamma, Omega, Npow, Q))
    Npow = mul(Npow, N)

assert mul(d, d) == zero(n) and mul(delta, delta) == zero(n)
assert prod(N, N, N) == zero(n)
assert [tr(x) for x in features] == [0, 0, 1, 0]
K = [[hs(x, y) for y in features] for x in features]
assert K == diag([1, 1, 1, 0])

# grade-even orders 0,2 form orthogonal unit features.
F = [features[0], features[2]]
v = [1, -1]


def combination(v, fs):
    a = zero(n)
    for c, f in zip(v, fs):
        a = add(a, [[c * x for x in row] for row in f])
    return a


assert hs(combination(v, F), combination(v, F)) == 2
assert hs(combination(v, F), combination(list(reversed(v)), F)) == -2

# Collapse of reflected features makes the twisted form nonnegative.
F2 = [features[2], features[2]]
for v in itertools.product(range(-3, 4), repeat=2):
    assert hs(combination(v, F2), combination(list(reversed(v)), F2)) >= 0

print("signed moments:", [tr(x) for x in features])
print("BKM Gram at faithful normalized p_i=1/5:", [[Fraction(x, 5) for x in row] for row in K])
print("even features at p_i=1/5: ordinary form = 2/5; involution-twisted form = -2/5")
print("collapsed reflected features: all 49 tested integer vectors nonnegative")

"""Finite cross-checks for the Lean sources. Run with Python 3.11 or later.

Uses exact rational arithmetic for the operator and alignment examples and
70 decimal digits for the logarithms. This is an independent numerical check.
"""
from decimal import Decimal as D, localcontext
from fractions import Fraction as F
from itertools import permutations


def table(m, n, f):
    return tuple(tuple(f(i, j) for j in range(n)) for i in range(m))


def margins(p):
    return tuple(map(sum, p)), tuple(map(sum, zip(*p)))


def max_error(x, y):
    if len(x) != len(y) or any(len(u) != len(v) for u, v in zip(x, y)):
        raise ValueError("Mismatched dimensions")
    return max(abs(a-b) for u, v in zip(x, y) for a, b in zip(u, v))


def lse(values):
    v = tuple(values)
    s = max(v)
    return s + sum((x-s).exp() for x in v).ln()


def log_plan(cost, eps, a, b, passes):
    if not a or not b or min(a + b) <= 0 or eps <= 0 or sum(a) != sum(b):
        raise ValueError("Positive margins of equal mass and positive temperature required")
    if len(cost) != len(a) or any(len(row) != len(b) for row in cost):
        raise ValueError("Cost and margin dimensions disagree")
    if passes < 1:
        raise ValueError("At least one row-column pass required")
    m, n = len(a), len(b)
    L = table(m, n, lambda i, j: -cost[i][j]/eps)
    v = (D(0),) * n
    for _ in range(passes):
        u = tuple(a[i].ln() - lse(L[i][j] + v[j] for j in range(n)) for i in range(m))
        v = tuple(b[j].ln() - lse(L[i][j] + u[i] for i in range(m)) for j in range(n))
    return table(m, n, lambda i, j: (L[i][j] + u[i] + v[j]).exp())


def energy(c, p, eps):
    return sum(x * (y + eps*x.ln()) for r, s in zip(p, c) for x, y in zip(r, s) if x)


def kl(p, q):
    return sum((x*(x/y).ln() if x else 0) - x + y
               for r, s in zip(p, q) for x, y in zip(r, s))


def rectangular():
    # Q is the exact Gibbs scaling for this constructed cost, even with
    # nonconstant gauge potentials. The competitor has the same margins and zeros.
    q = ((D('.10'), D('.20'), D('.10')), (D('.20'), D('.05'), D('.35')))
    p = ((D('.30'), D('.10'), D('0')), (D('0'), D('.15'), D('.45')))
    a, b = margins(q)
    assert margins(p) == (a, b)
    eps = D('.7')
    c = table(2, 3, lambda i, j: -eps*q[i][j].ln() + (2*i-1) + j*j)
    one = log_plan(c, eps, a, b, 1)
    r1, c1 = margins(one)
    assert max(abs(x-y) for x, y in zip(b, c1)) < D('1e-60')
    assert D('.007') < max(abs(x-y) for x, y in zip(a, r1)) < D('.008')
    out = log_plan(c, eps, a, b, 120)
    e = max_error(out, q)
    assert e < D('1e-48'), e
    diff = energy(c, p, eps) - energy(c, q, eps)
    assert diff > 0 and abs(diff-eps*kl(p, q)) < D('1e-65')
    conditional = table(2, 3, lambda i, j: q[i][j]/b[j])
    assert max(abs(x-1) for x in margins(conditional)[1]) < D('1e-65')
    assert all(abs(sum(x*y for x, y in zip(row, b))-ai) < D('1e-65')
               for ai, row in zip(a, conditional))
    print(f"PASS  2 by 3 log scaling, max entry error {e:.2E}, energy gap {diff:.10f}")
    print(f"PASS  first-pass row residual {abs(r1[0]-a[0]):.6f}, columns correct")
    print("PASS  conditional kernel maps input b to output a")


def annealing():
    a = (D(1), D(1))
    center = table(2, 2, lambda i, j: D('.5'))
    ties = table(2, 2, lambda i, j: D(0))
    clear = table(2, 2, lambda i, j: D(i != j))
    for eps in (D('1'), D('.1'), D('.01'), D('.001')):
        q = log_plan(ties, eps, a, a, 2)
        assert max_error(q, center) < D('1e-65')
        r = log_plan(clear, eps, a, a, 2)
        expected = 1/(1 + (-1/eps).exp())
        assert abs(r[0][0]-expected) < D('1e-65')
    print("PASS  ties retain the center, distinct costs give the predicted logistic weights")


def kraus_and_alignments():
    # Rational orthogonal mixing with a nonzero coherent off-diagonal readout.
    u = ((F(3, 5), F(-4, 5)), (F(4, 5), F(3, 5)))
    t = table(2, 2, lambda i, j: u[i][j]**2)
    assert margins(t) == ((1, 1), (1, 1))
    for x in (F(0), F(1, 7), F(1, 2), F(1)):
        p = (x, 1-x)
        rho = table(2, 2, lambda i, j: sum(u[i][k]*p[k]*u[j][k] for k in range(2)))
        assert tuple(rho[i][i] for i in range(2)) == tuple(
            F(9, 25)*p[i] + F(16, 25)*p[1-i] for i in range(2))
        assert (rho[0][1] == 0) == (x == F(1, 2))
    print("PASS  fixed permutation weights 9/25 and 16/25 reproduce the measured action")
    # Two derivations share a readout. The third uses a different permitted alignment.
    d = ((0, 1, 2), (0, 1, 2), (1, 2, 0))
    w = (F(1, 6), F(1, 3), F(1, 2))
    p = table(3, 3, lambda i, j: sum(a for a, s in zip(w, d) if s[i] == j))
    assert margins(p) == ((1, 1, 1),) * 2
    for s in set(permutations(range(3))) - set(d):
        assert any(all(s[i] != t[i] for t in d) for i in range(3))
    print("PASS  three derivations, two distinct alignments, four excluded permutations")


def full_support_restriction():
    # All edges occur in cyclic permutations. Every mixture has equal diagonal
    # entries, and a transposition violates that linear constraint.
    cyclic = {tuple((i + d) % 3 for i in range(3)) for d in range(3)}
    assert all({s[i] for s in cyclic} == set(range(3)) for i in range(3))
    for s in permutations(range(3)):
        diagonal = [int(s[i] == i) for i in range(3)]
        assert (len(set(diagonal)) == 1) == (s in cyclic)
    swap = (1, 0, 2)
    t = table(3, 3, lambda i, j: F(1, 12) + F(3, 4)*(swap[i] == j))
    assert margins(t) == ((1, 1, 1),)*2
    assert t[2][2] - t[0][0] == F(3, 4)
    assert all(sum(s[i] == swap[i] for i in range(3)) == 1 for s in cyclic)
    td = table(3, 3, lambda i, j: D(t[i][j].numerator)/D(t[i][j].denominator))
    c = table(3, 3, lambda i, j: -td[i][j].ln())
    a = (D(1),)*3
    assert max_error(log_plan(c, D(1), a, a, 1), td) < D('1e-65')
    print("PASS  all nine edges allowed, positive Sinkhorn optimum outside cyclic hull")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without Python optimization flags so assertions remain enabled")
    with localcontext() as ctx:
        ctx.prec = 70
        rectangular()
        annealing()
        kraus_and_alignments()
        full_support_restriction()

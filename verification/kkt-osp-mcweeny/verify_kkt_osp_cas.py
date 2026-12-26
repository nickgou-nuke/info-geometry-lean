#!/usr/bin/env python3
"""Exact symbolic SymPy verification for 5-graded KKT / para-Kähler / OSp / Cayley / McWeeny."""
import sympy as sp

def comm(A, B):
    return A * B - B * A

def str_form(Gamma, X, Y):
    return sp.simplify((Gamma * X * Y).trace())

def mat_zero(M):
    return all(sp.simplify(M[i, j]) == 0 for i in range(M.rows) for j in range(M.cols))

def check_1_five_graded_kkt_parakahler():
    # Exact KKT 5-grading on sl(4) / gl(2|2)-type grading operator H_gr = diag(1, 0, 0, -1)
    # eigenvalues of ad_{H_gr} are strictly in {-2, -1, 0, +1, +2}.
    H_gr = sp.diag(1, 0, 0, -1)
    Gamma = sp.diag(1, 1, -1, -1)  # even supertrace grading commuting with H_gr
    assert mat_zero(comm(Gamma, H_gr))

    # Build basis of grade spaces g_k (k in {-2, -1, 0, +1, +2})
    grades = {k: [] for k in (-2, -1, 0, 1, 2)}
    diag_vals = [1, 0, 0, -1]
    for i in range(4):
        for j in range(4):
            E = sp.zeros(4, 4)
            E[i, j] = 1
            k = diag_vals[i] - diag_vals[j]
            assert comm(H_gr, E) == k * E
            grades[k].append(E)

    # Verify sizes: g_{-2}:1, g_{-1}:4, g_0:6, g_{+1}:4, g_{+2}:1 (sum = 16)
    assert [len(grades[k]) for k in (-2, -1, 0, 1, 2)] == [1, 4, 6, 4, 1]

    # 1a. Grading closure [g_i, g_j] in g_{i+j} (and 0 if |i+j| > 2)
    for i in (-2, -1, 0, 1, 2):
        for j in (-2, -1, 0, 1, 2):
            for X in grades[i]:
                for Y in grades[j]:
                    C = comm(X, Y)
                    if abs(i + j) > 2:
                        assert mat_zero(C), f"Nonzero bracket at grade {i}+{j}"
                    else:
                        assert mat_zero(comm(H_gr, C) - (i + j) * C)

    # 1b. 3-step nilpotency of g_- and g_+
    g_minus = grades[-2] + grades[-1]
    g_plus = grades[1] + grades[2]
    for X in g_minus:
        for Y in g_minus:
            for Z in g_minus:
                assert mat_zero(comm(X, comm(Y, Z)))
    for X in g_plus:
        for Y in g_plus:
            for Z in g_plus:
                assert mat_zero(comm(X, comm(Y, Z)))

    # 1c. Para-Kähler bi-Lagrangian isotropy & g_0 orthogonality to m = g_- + g_+
    for X in g_minus:
        for Y in g_minus:
            assert str_form(Gamma, X, Y) == 0
    for X in g_plus:
        for Y in g_plus:
            assert str_form(Gamma, X, Y) == 0
    for X in grades[0]:
        for Y in g_minus + g_plus:
            assert str_form(Gamma, X, Y) == 0

    print("PASS Check 1: 5-graded KKT closure, 3-step nilpotency, para-Kähler isotropy, g_0 ⊥ m")

def check_2_peirce_double_bracket():
    # Exact symbolic 3x3 projector P = diag(1, 0, 0) + arbitrary symbolic X, and
    # general 2x2 non-diagonal idempotent P(a, b, c) with P^2 = P.
    t, u, v, w = sp.symbols("t u v w")
    x11, x12, x13, x21, x22, x23, x31, x32, x33 = sp.symbols("x11 x12 x13 x21 x22 x23 x31 x32 x33")
    y11, y22, y23, y32, y33 = sp.symbols("y11 y22 y23 y32 y33")

    P = sp.diag(1, 0, 0)
    Q = sp.eye(3) - P
    Gamma = sp.diag(1, 1, -1)  # commutes with P
    X = sp.Matrix([[x11, x12, x13], [x21, x22, x23], [x31, x32, x33]])
    Y = sp.Matrix([[y11, 0, 0], [0, y22, y23], [0, y32, y33]])  # general centralizer g_0 of P
    assert mat_zero(comm(P, Y))
    assert mat_zero(comm(Gamma, P))

    adP1 = comm(P, X)
    adP2 = comm(P, adP1)
    adP3 = comm(P, adP2)

    assert mat_zero(adP3 - adP1)
    assert mat_zero(adP2 - (P * X * Q + Q * X * P))
    assert mat_zero(comm(P, comm(P, Y)))
    assert str_form(Gamma, Y, adP2) == 0

    # Also test a general non-diagonal 2x2 idempotent P = [[a, b], [c, 1-a]] with b*c = a*(1-a)
    a, b = sp.symbols("a b")
    c = a * (1 - a) / b
    P2 = sp.Matrix([[a, b], [c, 1 - a]])
    assert mat_zero(P2 * P2 - P2)
    X2 = sp.Matrix([[t, u], [v, w]])
    Q2 = sp.eye(2) - P2
    assert mat_zero(comm(P2, comm(P2, comm(P2, X2))) - comm(P2, X2))
    assert mat_zero(comm(P2, comm(P2, X2)) - (P2 * X2 * Q2 + Q2 * X2 * P2))

    print("PASS Check 2: Peirce ad_P^3 = ad_P, double-bracket = P X Q + Q X P, Str(Γ Y [P,[P,X]]) = 0")

def check_3_osp_cayley_mcweeny():
    # Explicit OSp(2|2) orthosymplectic metric J = diag(I_2, [[0, 1], [-1, 0]])
    J = sp.Matrix([
        [1, 0,  0, 0],
        [0, 1,  0, 0],
        [0, 0,  0, 1],
        [0, 0, -1, 0],
    ])
    # Symbolic even J-self-adjoint P and H (J*X = X^T * J), plus exact odd OSp(2|2) check
    p1, p2, p3, p4 = sp.symbols("p1 p2 p3 p4")
    h1, h2, h3, h4, h5 = sp.symbols("h1 h2 h3 h4 h5")
    P = sp.Matrix([
        [p1, p2, 0,  0],
        [p2, p3, 0,  0],
        [0,  0,  p4, 0],
        [0,  0,  0,  p4],
    ])
    H = sp.Matrix([
        [h1, h2, 0,  0],
        [h2, h3, 0,  0],
        [0,  0,  h4, 0],
        [0,  0,  0,  h4],
    ])
    # Verify exact J-self-adjointness of P and H
    assert mat_zero(J * P - P.T * J)
    assert mat_zero(J * H - H.T * J)

    # Also verify odd OSp(2|2) supertranspose pairing: for M = [[A, B], [C, D]],
    # M^st = [[A^T, -C^T], [B^T, D^T]]; check a genuine odd OSp(2|2) generator
    # with symbolic parameter h5 satisfies J * H_odd = -H_odd^st * J (in osp(2|2) odd part).
    def supertranspose(M):
        A, B, C, D = M[:2, :2], M[:2, 2:], M[2:, :2], M[2:, 2:]
        return sp.BlockMatrix([[A.T, -C.T], [B.T, D.T]]).as_explicit()

    H_odd = sp.Matrix([
        [0,   0,  h5, 0],
        [0,   0,  0,  0],
        [0,   0,  0,  0],
        [-h5, 0,  0,  0],
    ])
    assert mat_zero(J * H_odd + supertranspose(H_odd) * J)

    # 3a. Omega = [P, H] is J-skew-adjoint: J * Omega = -Omega^T * J
    Omega = comm(P, H)
    assert mat_zero(J * Omega + Omega.T * J)

    # 3b. Nested BCH commutators ad_Omega^k(P) preserve J-self-adjointness (k = 1..4)
    Ck = P
    for k in range(1, 5):
        Ck = comm(Omega, Ck)
        assert mat_zero(J * Ck - Ck.T * J), f"BCH commutator k={k} broke J-adjointness"

    # 3c. Cayley transform U = (I - alpha*Omega)^{-1} (I + alpha*Omega) satisfies U^T J U = J
    alpha = sp.Symbol("alpha")
    I4 = sp.eye(4)
    # Build general 2-parameter J-skew-adjoint Omega_gen in osp(2|2) even part: so(2) ⊕ sp(2)
    w, s = sp.symbols("w s")
    Omega_gen = sp.Matrix([
        [0, -w, 0,  0],
        [w,  0, 0,  0],
        [0,  0, s,  0],
        [0,  0, 0, -s],
    ])
    assert mat_zero(J * Omega_gen + Omega_gen.T * J)
    U = (I4 - alpha * Omega_gen).inv() * (I4 + alpha * Omega_gen)
    assert mat_zero(U.T * J * U - J)

    # Cayley conjugation preserves J-adjointness and idempotence (use rational projector P_id)
    P_id = sp.Matrix([
        [sp.Rational(1, 2), sp.Rational(1, 2), 0, 0],
        [sp.Rational(1, 2), sp.Rational(1, 2), 0, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 1],
    ])
    assert mat_zero(P_id * P_id - P_id)
    assert mat_zero(J * P_id - P_id.T * J)
    P_next = U * P_id * U.inv()
    assert mat_zero(P_next * P_next - P_next)
    assert mat_zero(J * P_next - P_next.T * J)

    # 3d. McWeeny M(P) = 3 P^2 - 2 P^3 preserves J-adjointness and obeys exact quadratic defect law
    M_P = 3 * P * P - 2 * P * P * P
    assert mat_zero(J * M_P - M_P.T * J)
    d = P * P - P
    assert mat_zero(M_P * M_P - M_P - d * d * (4 * P * P - 4 * P - 3 * I4))

    # McWeeny commutes with any element commuting with P (little group / OSp symmetry)
    g_sym = sp.Symbol("g_sym")
    G = sp.diag(1, 1, g_sym, g_sym)
    assert mat_zero(comm(G, P))
    assert mat_zero(comm(G, M_P))

    print("PASS Check 3: OSp(2|2) J-adjointness of BCH-4, Cayley U^T J U = J, McWeeny defect & equivariance")

if __name__ == "__main__":
    check_1_five_graded_kkt_parakahler()
    check_2_peirce_double_bracket()
    check_3_osp_cayley_mcweeny()
    print("ALL SYMPY CAS CHECKS PASSED (exact symbolic, zero floats)")

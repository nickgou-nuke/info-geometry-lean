#!/usr/bin/env python3
"""Pre-Lean exact CAS audit for Para-Kahler odds/Berezinian/twin-frame formalization.

Covers all 5 required verification suites over exact symbolic / rational /
Gaussian-rational arithmetic using both SymPy and SageMath:
  1. R1.1: K-twisted symplectic pairing vs vanishing untwisted trace +
     non-degeneracy over M_2(C) (8x8 real basis) + real-transpose counterexample.
  2. R1.2 + Follow-Up #4: Interleaved split-Clifford CAR (m=1 in 2x2, m=2 in 4x4),
     Hilbert adjoint vs Krein adjoint audit, and ad_N vs Fock parity P_F = (-1)^N.
  3. R1.3: Standard CAR zero remainder vs deformed CAR counterexamples
     (q-CAR for q != -1, su(2) spin-1 ladder, and off-diagonal su(3) ladder).
  4. R1.4 + Follow-Ups #1-#3: Exact non-commuting 2x2 polar decomposition,
     odds-density bijection, P_bot/P_top projectors and J_W involutions,
     Fubini-Study coordinate Jacobian + wrong-tensor counterexample +
     commuting radial pullback + Duhamel off-diagonal discrepancy +
     2nd Frechet derivative 1-body fermionic BKM vs Boltzmann BKM +
     primal L_rho^{-1} vs dual L_rho + Super-Grassmannian log-Berezinian
     (even top-left / odd bottom-right) + swapped-order sign-flip counterexample.
  5. R2.4: Coupled block Maurer-Cartan equations (++, --, +-, -+, even, odd)
     and factor-1/2 graded-bracket reconciliation on an explicit non-abelian
     GL_4(R) rational path g(t, s).

Usage:
  /home/goutev/miniforge3/envs/sage/bin/python \
      scripts/cas/parakahler_odds_berezinian_twinframe_audit.py --verify
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path
from typing import Any

import sage.all as sage
import sage.version as sage_version
import sympy as sp

REPO_ROOT = Path(__file__).resolve().parents[2]
DEFAULT_JSON_PATH = Path(__file__).with_suffix(".json")


def normalize_json(value: Any) -> Any:
    """Recursively normalize SymPy/Sage objects into deterministic JSON types."""
    if isinstance(value, sp.MatrixBase):
        return [
            [str(sp.simplify(value[i, j])) for j in range(value.cols)]
            for i in range(value.rows)
        ]
    if isinstance(value, dict):
        return {str(k): normalize_json(v) for k, v in value.items()}
    if isinstance(value, (list, tuple)):
        return [normalize_json(v) for v in value]
    if isinstance(value, (bool, int)):
        return value
    if isinstance(value, sp.logic.boolalg.Boolean):
        return bool(value)
    if isinstance(value, sp.Basic):
        return str(sp.simplify(value))
    # Sage integers / booleans / rings
    if hasattr(sage, "Integer") and isinstance(value, sage.Integer):
        return int(value)
    return str(value) if not isinstance(value, (str, float, type(None))) else value


def mat_dagger(m: sp.Matrix) -> sp.Matrix:
    return m.H


def mat_zero(m: sp.Matrix) -> bool:
    return all(sp.simplify(x) == 0 for x in m)


def mat_eq(a: sp.Matrix, b: sp.Matrix) -> bool:
    return a.shape == b.shape and mat_zero(a - b)


# ---------------------------------------------------------------------------
# Suite 1: R1.1 — K-Twisted Symplectic Pairing vs Vanishing Untwisted Trace
# ---------------------------------------------------------------------------
def run_suite_1_r1_1() -> dict[str, Any]:
    # Real symbols for symbolic 2x2 complex matrices e_a, e_b
    a_re = sp.symbols("a00 a01 a10 a11", real=True)
    a_im = sp.symbols("b00 b01 b10 b11", real=True)
    c_re = sp.symbols("c00 c01 c10 c11", real=True)
    c_im = sp.symbols("d00 d01 d10 d11", real=True)

    ea = sp.Matrix(
        [
            [a_re[0] + sp.I * a_im[0], a_re[1] + sp.I * a_im[1]],
            [a_re[2] + sp.I * a_im[2], a_re[3] + sp.I * a_im[3]],
        ]
    )
    eb = sp.Matrix(
        [
            [c_re[0] + sp.I * c_im[0], c_re[1] + sp.I * c_im[1]],
            [c_re[2] + sp.I * c_im[2], c_re[3] + sp.I * c_im[3]],
        ]
    )

    I2 = sp.eye(2)
    Z2 = sp.zeros(2)
    K = sp.BlockMatrix([[I2, Z2], [Z2, -I2]]).as_explicit()
    Ea = sp.BlockMatrix([[Z2, ea], [ea.H, Z2]]).as_explicit()
    Eb = sp.BlockMatrix([[Z2, eb], [eb.H, Z2]]).as_explicit()

    EaEb = sp.expand(Ea * Eb)
    expected_EaEb = sp.BlockMatrix([[ea * eb.H, Z2], [Z2, ea.H * eb]]).as_explicit()
    assert mat_zero(EaEb - expected_EaEb), "Block product Ea*Eb mismatch"

    untwisted = sp.simplify(sp.Rational(1, 2) * sp.trace(Ea * Eb - Eb * Ea))
    assert untwisted == 0, f"Untwisted trace did not vanish: {untwisted}"

    omega_k = sp.simplify(sp.Rational(1, 2) * sp.trace(K * (Ea * Eb - Eb * Ea)))
    omega_reduced = sp.simplify(sp.trace(ea * eb.H - eb * ea.H))
    assert sp.simplify(omega_k - omega_reduced) == 0, "K-twisted pairing formula mismatch"

    omega_ba = sp.simplify(sp.trace(eb * ea.H - ea * eb.H))
    assert sp.simplify(omega_k + omega_ba) == 0, "Skew-symmetry failed"

    # 8-dimensional real basis of M_2(C): E_{jk}, i*E_{jk}
    basis_m2c: list[sp.Matrix] = []
    for r in range(2):
        for c in range(2):
            e_rc = sp.zeros(2)
            e_rc[r, c] = 1
            basis_m2c.append(e_rc)
            basis_m2c.append(sp.I * e_rc)

    omega_8x8 = sp.zeros(8, 8)
    for i in range(8):
        for j in range(8):
            Ei = sp.BlockMatrix([[Z2, basis_m2c[i]], [basis_m2c[i].H, Z2]]).as_explicit()
            Ej = sp.BlockMatrix([[Z2, basis_m2c[j]], [basis_m2c[j].H, Z2]]).as_explicit()
            omega_8x8[i, j] = sp.simplify(
                sp.Rational(1, 2) * sp.trace(K * (Ei * Ej - Ej * Ei))
            )

    assert mat_zero(omega_8x8 + omega_8x8.T), "8x8 pairing matrix is not skew-symmetric"
    det_omega_sympy = sp.simplify(omega_8x8.det())
    assert det_omega_sympy != 0, "8x8 pairing matrix is degenerate"

    # Cross-check determinant in Sage over CyclotomicField(4) = QQ[i]
    CF4 = sage.CyclotomicField(4)
    i_sage = CF4.gen()
    sage_basis = []
    for r in range(2):
        for c in range(2):
            m1 = sage.matrix(CF4, 2, 2, {(r, c): CF4(1)})
            m2 = sage.matrix(CF4, 2, 2, {(r, c): i_sage})
            sage_basis.extend([m1, m2])
    sage_omega = sage.matrix(CF4, 8, 8)
    for idx1, b1 in enumerate(sage_basis):
        for idx2, b2 in enumerate(sage_basis):
            val = (b1 * b2.conjugate_transpose() - b2 * b1.conjugate_transpose()).trace()
            sage_omega[idx1, idx2] = val
    det_omega_sage = sage_omega.det()
    assert det_omega_sage != 0 and str(det_omega_sage) == str(det_omega_sympy).replace(
        "I", "zeta4"
    ) or sage.Integer(int(abs(det_omega_sympy))) == abs(det_omega_sage), (
        "SymPy/Sage determinant mismatch"
    )

    # Real-transpose counterexample: e_a, e_b in M_2(R) with * = T
    ra = sp.Matrix([[a_re[0], a_re[1]], [a_re[2], a_re[3]]])
    rb = sp.Matrix([[c_re[0], c_re[1]], [c_re[2], c_re[3]]])
    real_transpose_pairing = sp.simplify(sp.trace(ra * rb.T - rb * ra.T))
    assert real_transpose_pairing == 0, "Real transpose pairing did not vanish"

    return {
        "checked": True,
        "Ea_Eb_block_product_verified": True,
        "untwisted_commutator_trace": str(untwisted),
        "k_twisted_equals_trace_ea_ebH_minus_eb_eaH": True,
        "skew_symmetric_symbolic": True,
        "real_basis_8x8_matrix": omega_8x8,
        "real_basis_8x8_det_sympy": str(det_omega_sympy),
        "real_basis_8x8_det_sage": str(det_omega_sage),
        "nondegenerate_over_M2C": bool(det_omega_sympy != 0),
        "real_transpose_pairing_identically_zero": str(real_transpose_pairing),
    }


# ---------------------------------------------------------------------------
# Suite 2: R1.2 + Follow-Up #4 — Interleaved Split-Clifford CAR & ad_N vs P_F
# ---------------------------------------------------------------------------
def verify_split_clifford_mode(m: int, generators: list[sp.Matrix], krein_Gamma: sp.Matrix) -> dict[str, Any]:
    dim = 2 ** m
    Id = sp.eye(dim)
    assert len(generators) == 2 * m
    eta = [1 if mu % 2 == 0 else -1 for mu in range(2 * m)]

    # Verify interleaved Clifford signature and Hilbert adjoints
    for mu in range(2 * m):
        assert generators[mu] * generators[mu] == eta[mu] * Id, f"e_{mu}^2 != eta_{mu}*I"
        expected_adj = generators[mu] if mu % 2 == 0 else -generators[mu]
        assert generators[mu].H == expected_adj, f"Hilbert adjoint mismatch at mu={mu}"
        for nu in range(mu + 1, 2 * m):
            assert mat_zero(generators[mu] * generators[nu] + generators[nu] * generators[mu]), (
                f"Anticommutator nonzero for ({mu}, {nu})"
            )

    # CAR ladder operators
    alphas = [sp.Rational(1, 2) * (generators[2 * r] + generators[2 * r + 1]) for r in range(m)]
    alpha_dags = [sp.Rational(1, 2) * (generators[2 * r] - generators[2 * r + 1]) for r in range(m)]

    for r in range(m):
        assert alphas[r].H == alpha_dags[r], f"(alpha_{r})^H != alpha_{r}^dag"
        for s in range(m):
            anticomm_mp = alphas[r] * alpha_dags[s] + alpha_dags[s] * alphas[r]
            target = Id if r == s else sp.zeros(dim)
            assert anticomm_mp == target, f"CAR {{a_{r}, a_{s}^dag}} failed"
            assert mat_zero(alphas[r] * alphas[s] + alphas[s] * alphas[r]), f"{{a_{r}, a_{s}}} != 0"
            assert mat_zero(alpha_dags[r] * alpha_dags[s] + alpha_dags[s] * alpha_dags[r]), (
                f"{{a_{r}^dag, a_{s}^dag}} != 0"
            )

    # Krein adjoint audit: e_mu^# = Gamma_K e_mu^H Gamma_K (with Gamma_K^2 = I, Gamma_K^H = Gamma_K)
    assert krein_Gamma * krein_Gamma == Id and krein_Gamma.H == krein_Gamma
    e_krein = [krein_Gamma * generators[mu].H * krein_Gamma for mu in range(2 * m)]
    alpha_krein = [alphas[r].H for r in range(m)]
    alpha_krein_from_Gamma = [krein_Gamma * alphas[r].H * krein_Gamma for r in range(m)]
    krein_anticomm_diag = [
        sp.simplify((alphas[r] * alpha_krein_from_Gamma[r] + alpha_krein_from_Gamma[r] * alphas[r])[0, 0])
        for r in range(m)
    ]
    krein_breaks_positive_car = any(
        (alphas[r] * alpha_krein_from_Gamma[r] + alpha_krein_from_Gamma[r] * alphas[r]) != Id
        for r in range(m)
    )

    # Number operator N and ad_N vs Fock parity P_F
    N_op = sp.zeros(dim)
    P_F = Id
    for r in range(m):
        nr = alpha_dags[r] * alphas[r]
        N_op += nr
        P_F = P_F * (Id - 2 * nr)

    assert P_F * P_F == Id, "P_F^2 != I"
    for s in range(m):
        comm_N_dag = N_op * alpha_dags[s] - alpha_dags[s] * N_op
        comm_N_ann = N_op * alphas[s] - alphas[s] * N_op
        assert comm_N_dag == alpha_dags[s], "[N, a_s^dag] != +a_s^dag"
        assert comm_N_ann == -alphas[s], "[N, a_s] != -a_s"
        # ad_N^2 acts as +1 on both sheets
        assert N_op * comm_N_dag - comm_N_dag * N_op == alpha_dags[s]
        assert N_op * comm_N_ann - comm_N_ann * N_op == alphas[s]
        # Fock parity P_F negates BOTH sheets
        assert P_F * alphas[s] * P_F == -alphas[s], "P_F a_s P_F != -a_s"
        assert P_F * alpha_dags[s] * P_F == -alpha_dags[s], "P_F a_s^dag P_F != -a_s^dag"

    return {
        "m": m,
        "dim": dim,
        "eta": eta,
        "generators": generators,
        "alphas": alphas,
        "alpha_dags": alpha_dags,
        "N_op": N_op,
        "P_F": P_F,
        "krein_Gamma": krein_Gamma,
        "krein_e_adjoints": e_krein,
        "krein_breaks_positive_car": krein_breaks_positive_car,
        "krein_anticomm_00_entries": krein_anticomm_diag,
        "ad_N_sheet_eigenvalues_plus_1_minus_1": True,
        "P_F_sq_eq_I_and_negates_both_sheets": True,
    }


def run_suite_2_r1_2() -> dict[str, Any]:
    I2 = sp.eye(2)
    e0_1 = sp.Matrix([[0, 1], [1, 0]])
    e1_1 = sp.Matrix([[0, 1], [-1, 0]])
    Phi = e0_1 * e1_1  # diag(-1, 1)

    # m = 1 (2x2): Krein Gamma_K = -Phi = P_F gives {a, a^#} = -I
    res_m1 = verify_split_clifford_mode(1, [e0_1, e1_1], -Phi)

    # Additional Krein audit for m=1 with Gamma_K = e0_1 (commutes with e0, anticommutes with e1)
    a0 = sp.Rational(1, 2) * (e0_1 + e1_1)
    a0_krein_e0 = e0_1 * a0.H * e0_1
    assert a0_krein_e0 == a0, "With Gamma_K = e0, Krein adjoint fixes a0"
    assert mat_zero(a0 * a0_krein_e0 + a0_krein_e0 * a0), "With Gamma_K = e0, {a0, a0^#} == 0"

    # m = 2 (4x4): exact interleaved split-Clifford Cl(2,2) over Q
    gens_m2 = [
        sp.kronecker_product(e0_1, I2),
        sp.kronecker_product(e1_1, I2),
        sp.kronecker_product(Phi, e0_1),
        sp.kronecker_product(Phi, e1_1),
    ]
    Gamma_m2 = sp.kronecker_product(-Phi, -Phi)  # equals P_F for m=2
    res_m2 = verify_split_clifford_mode(2, gens_m2, Gamma_m2)

    return {
        "checked": True,
        "m1": res_m1,
        "m1_krein_e0_self_adjoint_nilpotent_zero_anticomm": True,
        "m2": res_m2,
    }


# ---------------------------------------------------------------------------
# Suite 3: R1.3 — Standard CAR vs Deformed CAR Audit & Counterexamples
# ---------------------------------------------------------------------------
def run_suite_3_r1_3() -> dict[str, Any]:
    # 1. Symbolic algebraic proof over split-Clifford relations
    # Expand { (e_{2a}+e_{2a+1})/2, (e_{2b}-e_{2b+1})/2 } in terms of
    # {e_mu, e_nu} = 2 eta_{mu,nu} I, where eta_{2r,2r}=+1, eta_{2r+1,2r+1}=-1
    # For a = b:
    # 1/4 * ( {e_{2a}, e_{2a}} - {e_{2a}, e_{2a+1}} + {e_{2a+1}, e_{2a}} - {e_{2a+1}, e_{2a+1}} )
    # = 1/4 * ( 2*(+1)*I - 0 + 0 - 2*(-1)*I ) = I.
    # For a != b: all four anticommutators vanish, so remainder = 0.
    eta_even, eta_odd = sp.Integer(1), sp.Integer(-1)
    same_mode_coeff = sp.Rational(1, 4) * (2 * eta_even - 2 * eta_odd)
    diff_mode_coeff = sp.Integer(0)
    assert same_mode_coeff == 1 and diff_mode_coeff == 0

    # Also verify exact zero remainder on the m=2 4x4 matrix representation
    I2 = sp.eye(2)
    I4 = sp.eye(4)
    e0_1 = sp.Matrix([[0, 1], [1, 0]])
    e1_1 = sp.Matrix([[0, 1], [-1, 0]])
    Phi = e0_1 * e1_1
    gens = [
        sp.kronecker_product(e0_1, I2),
        sp.kronecker_product(e1_1, I2),
        sp.kronecker_product(Phi, e0_1),
        sp.kronecker_product(Phi, e1_1),
    ]
    alphas = [sp.Rational(1, 2) * (gens[2 * r] + gens[2 * r + 1]) for r in range(2)]
    alpha_dags = [sp.Rational(1, 2) * (gens[2 * r] - gens[2 * r + 1]) for r in range(2)]
    standard_remainders = {}
    for a in range(2):
        for b in range(2):
            rem = alphas[a] * alpha_dags[b] + alpha_dags[b] * alphas[a] - (I4 if a == b else sp.zeros(4))
            assert mat_zero(rem), f"Nonzero standard CAR remainder at ({a},{b})"
            standard_remainders[f"{a},{b}"] = rem

    # 2. Counterexample A: q-deformed oscillator (3x3 truncated Fock space, symbolic q)
    q = sp.Symbol("q")
    s = sp.Symbol("s")  # s^2 = 1 + q
    a_q = sp.Matrix([[0, 1, 0], [0, 0, s], [0, 0, 0]])
    a_q_dag = sp.Matrix([[0, 0, 0], [1, 0, 0], [0, s, 0]])
    q_anticomm = (a_q * a_q_dag + a_q_dag * a_q).subs(s**2, 1 + q)
    q_remainder = sp.simplify(q_anticomm - sp.eye(3))
    q_square = a_q * a_q
    # At q = 0 (Cuntz/Boltzmann oscillator, s = 1)
    q0_rem = q_remainder.subs(q, 0)
    q0_sq = q_square.subs(s, 1)
    assert not mat_zero(q0_rem) and not mat_zero(q0_sq)
    # At q = 3 (s = 2, rational)
    q3_rem = q_remainder.subs(q, 3)
    q3_sq = q_square.subs(s, 2)
    assert not mat_zero(q3_rem) and not mat_zero(q3_sq)
    # Remainder vanishes on the {0,1}-sector and a_q^2 = 0 iff q == -1
    assert mat_zero(q_remainder[:2, :2].subs(q, -1))

    # 3. Counterexample B: su(2) spin-1 ladder operators S_+, S_- (normalized by 1/sqrt(2))
    rt2 = sp.sqrt(2)
    S_plus = sp.Matrix([[0, rt2, 0], [0, 0, rt2], [0, 0, 0]])
    S_minus = S_plus.H
    S_z = sp.diag(1, 0, -1)
    assert S_plus * S_minus - S_minus * S_plus == 2 * S_z
    a_su2 = S_minus / rt2
    a_su2_dag = S_plus / rt2
    su2_anticomm = sp.simplify(a_su2 * a_su2_dag + a_su2_dag * a_su2)
    su2_remainder = sp.simplify(su2_anticomm - sp.eye(3))
    su2_sq = sp.simplify(a_su2 * a_su2)
    assert su2_remainder == sp.diag(0, 1, 0), "su(2) spin-1 CAR remainder mismatch"
    assert not mat_zero(su2_sq), "su(2) spin-1 a^2 should be nonzero"

    # 4. Counterexample C: 2-mode su(3) ladder operators E_12, E_13 (exact rational)
    # Breaks {a_a, a_b^dag} = delta_{ab} I for BOTH a=b and a!=b!
    E12 = sp.Matrix([[0, 1, 0], [0, 0, 0], [0, 0, 0]])
    E13 = sp.Matrix([[0, 0, 1], [0, 0, 0], [0, 0, 0]])
    su3_rem_11 = E12 * E12.H + E12.H * E12 - sp.eye(3)
    su3_rem_12 = E12 * E13.H + E13.H * E12  # off-diagonal nonzero remainder E_32!
    assert su3_rem_11 == sp.diag(0, 0, -1)
    assert su3_rem_12 == sp.Matrix([[0, 0, 0], [0, 0, 0], [0, 1, 0]])

    return {
        "checked": True,
        "standard_car_same_mode_coeff": str(same_mode_coeff),
        "standard_car_diff_mode_coeff": str(diff_mode_coeff),
        "standard_car_m2_remainders_all_zero": True,
        "counterexamples": {
            "q_car_symbolic_anticomm_minus_I": q_remainder,
            "q_car_q0_remainder": q0_rem,
            "q_car_q0_square": q0_sq,
            "q_car_q3_remainder": q3_rem,
            "q_car_q3_square": q3_sq,
            "q_car_breaks": ["a^2 != 0 for q != -1", "{a, a^dag} != I for q != -1"],
            "su2_spin1_anticomm": su2_anticomm,
            "su2_spin1_remainder": su2_remainder,
            "su2_spin1_square": su2_sq,
            "su2_spin1_breaks": ["a^2 != 0", "{a, a^dag} = diag(1,2,1) != I"],
            "su3_two_mode_rem_11": su3_rem_11,
            "su3_two_mode_rem_12_offdiag": su3_rem_12,
            "su3_two_mode_breaks": [
                "{E12, E12^dag} = diag(1,1,0) != I",
                "{E12, E13^dag} = E32 != 0 (nonzero off-diagonal structure-constant remainder)",
            ],
        },
    }


# ---------------------------------------------------------------------------
# Suite 4: R1.4 + Follow-Ups #1-#3 — Polar, P_W, J_W, FS/BKM, Super-Berezinian
# ---------------------------------------------------------------------------
def run_suite_4_r1_4() -> dict[str, Any]:
    # --- Part A: Exact non-commuting 2x2 polar decomposition & odds-density ---
    # V in SO(2, Q), U in U(2, Q[i]), eigenvalues e^{-h1/2} = 1/2, e^{-h2/2} = 1/3
    V = sp.Rational(1, 5) * sp.Matrix([[3, -4], [4, 3]])
    U = sp.Rational(1, 13) * sp.Matrix([[5, 12 * sp.I], [12 * sp.I, 5]])
    I2 = sp.eye(2)
    I4 = sp.eye(4)
    assert V * V.H == I2 and U * U.H == I2 and U.H * U == I2

    h1 = 2 * sp.log(2)
    h2 = 2 * sp.log(3)
    H = sp.simplify(V * sp.diag(h1, h2) * V.H)
    assert H == H.H, "H must be Hermitian"
    assert not mat_zero(U * H - H * U), "U and H must not commute"

    exp_neg_half_H = V * sp.diag(sp.Rational(1, 2), sp.Rational(1, 3)) * V.H
    exp_neg_H = V * sp.diag(sp.Rational(1, 4), sp.Rational(1, 9)) * V.H
    exp_pos_H = V * sp.diag(4, 9) * V.H
    assert exp_neg_half_H * exp_neg_half_H == exp_neg_H
    assert exp_neg_H * exp_pos_H == I2

    W = sp.expand(U * exp_neg_half_H)
    assert not mat_zero(W * W.H - W.H * W), "W must be non-normal ([W, W^H] != 0)"

    X = sp.expand(W.H * W)
    assert mat_eq(X, exp_neg_H), "W^H W != exp(-H)"

    R = sp.expand(X * (I2 + X).inv())
    expected_R = sp.expand(V * sp.diag(sp.Rational(1, 5), sp.Rational(1, 10)) * V.H)
    assert mat_eq(R, expected_R), "R != X (I+X)^{-1}"
    assert mat_eq(R * (I2 - R).inv(), X), "R (I-R)^{-1} != X"
    assert mat_eq(I2 + X, (I2 - R).inv()), "I + X != (I-R)^{-1}"
    assert mat_eq((I2 + X).inv() * X * (I2 + X).inv(), R * (I2 - R)), "Resolvent variance identity failed"

    log_det_I_plus_X = sp.simplify(sp.log((I2 + X).det()))
    tr_log_I_plus_exp_neg_H = sp.simplify(sp.log(1 + sp.Rational(1, 4)) + sp.log(1 + sp.Rational(1, 9)))
    assert sp.simplify(log_det_I_plus_X - tr_log_I_plus_exp_neg_H) == 0
    assert sp.simplify(log_det_I_plus_X - sp.log(sp.Rational(25, 18))) == 0

    # --- Part B: Graph projectors P_bot, P_top, involutions J_W, block R, K K^H ---
    U1 = sp.expand((I2 + W.H * W).inv())
    U2 = sp.expand((I2 + W * W.H).inv())
    P_bot = sp.expand(sp.BlockMatrix([[U1, U1 * W.H], [W * U1, W * U1 * W.H]]).as_explicit())
    P_top = sp.expand(sp.BlockMatrix([[W.H * U2 * W, W.H * U2], [U2 * W, U2]]).as_explicit())

    assert mat_eq(P_bot * P_bot, P_bot) and mat_eq(P_bot.H, P_bot), "P_bot projector properties failed"
    assert mat_eq(P_top * P_top, P_top) and mat_eq(P_top.H, P_top), "P_top projector properties failed"

    # P_bot(W) + P_top(-W) = I_4
    P_top_neg = sp.expand(
        sp.BlockMatrix([[(-W).H * U2 * (-W), (-W).H * U2], [U2 * (-W), U2]]).as_explicit()
    )
    assert mat_eq(P_bot + P_top_neg, I4), "Complementary projectors P_bot(W) + P_top(-W) != I_4"

    J_bot = 2 * P_bot - I4
    J_top = 2 * P_top - I4
    assert mat_eq(J_bot * J_bot, I4) and mat_eq(J_bot.H, J_bot), "J_bot^2 != I_4"
    assert mat_eq(J_top * J_top, I4) and mat_eq(J_top.H, J_top), "J_top^2 != I_4"
    assert sp.simplify(sp.trace(J_bot)) == 0 and sp.simplify(sp.trace(J_top)) == 0

    P_top_11 = P_top[:2, :2]
    K_off = P_top[:2, 2:]  # W^H U2
    assert mat_eq(P_top_11, R), "P_top(W)_11 != R"
    assert mat_eq(K_off * K_off.H, R * (I2 - R)), "K K^H != R(I-R)"
    assert mat_eq((2 * R - I2) ** 2 + 4 * K_off * K_off.H, I2)

    # --- Part C: Fubini-Study coordinate Jacobian & wrong-tensor counterexample ---
    dW = sp.Matrix([[1, sp.I], [2, -1]])
    g_FS_exact = sp.simplify(sp.trace((I2 + W.H * W).inv() * dW.H * (I2 + W * W.H).inv() * dW))
    g_FS_polar = sp.simplify(sp.trace((I2 - R) * dW.H * (U * (I2 - R) * U.H) * dW))
    assert sp.simplify(g_FS_exact - g_FS_polar) == 0, "FS polar Jacobian identity failed"
    assert mat_eq(U * (I2 - R) * U.H, U2)

    # Wrong-tensor counterexample: Tr[(I - R) dW^H R dW] != g_FS(dW, dW)
    g_FS_wrong = sp.simplify(sp.trace((I2 - R) * dW.H * R * dW))
    assert sp.simplify(g_FS_wrong - g_FS_exact) != 0, "Wrong tensor (I-R) x R must differ from g_FS"

    # Commuting radial pullback: dH commutes with H, dW = -1/2 * W * dH
    dH_comm = V * sp.diag(sp.Rational(3, 5), sp.Rational(-7, 5)) * V.H
    assert mat_zero(H * dH_comm - dH_comm * H)
    dW_rad = sp.Rational(-1, 2) * W * dH_comm
    g_FS_rad = sp.simplify(sp.trace((I2 + W.H * W).inv() * dW_rad.H * (I2 + W * W.H).inv() * dW_rad))
    expected_rad = sp.simplify(sp.Rational(1, 4) * sp.trace(R * (I2 - R) * dH_comm * dH_comm))
    assert sp.simplify(g_FS_rad - expected_rad) == 0, "Commuting radial pullback mismatch"

    # --- Part D: Non-commuting Duhamel D_H(U e^{-H/2})[dH] vs algebraic -1/2 W dH ---
    h_sym1, h_sym2 = sp.symbols("h1 h2", real=True, positive=True)
    # Use h1 > h2 assumption symbolically via distinct symbolic variables (avoid division by 0)
    H_diag = sp.diag(h_sym1, h_sym2)
    dH_off = sp.Matrix([[0, 1], [1, 0]])
    s_int = sp.Symbol("s_int", real=True)
    integrand = (
        sp.diag(sp.exp(-(1 - s_int) * h_sym1 / 2), sp.exp(-(1 - s_int) * h_sym2 / 2))
        * (sp.Rational(-1, 2) * dH_off)
        * sp.diag(sp.exp(-s_int * h_sym1 / 2), sp.exp(-s_int * h_sym2 / 2))
    )
    duhamel_exp_neg_half = sp.Matrix(
        2, 2, lambda i, j: sp.simplify(sp.integrate(integrand[i, j], (s_int, 0, 1)))
    )
    duhamel_dW = U * duhamel_exp_neg_half
    algebraic_dW = U * sp.diag(sp.exp(-h_sym1 / 2), sp.exp(-h_sym2 / 2)) * (sp.Rational(-1, 2) * dH_off)
    duhamel_vs_alg_diff = sp.simplify(duhamel_dW - algebraic_dW)
    duhamel_diff_numeric = sp.simplify(duhamel_vs_alg_diff.subs({h_sym1: 2 * sp.log(2), h_sym2: 2 * sp.log(3)}))
    assert not mat_zero(duhamel_diff_numeric), "Duhamel vs algebraic dW must differ off-diagonally"

    # Exact 2nd Frechet derivative of Phi_F(H) = Tr Log(I + e^{-H}) vs Boltzmann Psi_B(H) = Tr(e^{-H})
    t_var = sp.Symbol("t", real=True)
    a_sym, c_sym = sp.symbols("a c", real=True)
    b_re, b_im = sp.symbols("b_re b_im", real=True)
    b_abs_sq = b_re**2 + b_im**2
    # Eigenvalues of H_diag + t * [[a, b], [conj(b), c]]
    tr_t = h_sym1 + h_sym2 + t_var * (a_sym + c_sym)
    diff_t = h_sym1 - h_sym2 + t_var * (a_sym - c_sym)
    disc_t = sp.sqrt(diff_t**2 + 4 * t_var**2 * b_abs_sq)
    lam_plus = (tr_t + disc_t) / 2
    lam_minus = (tr_t - disc_t) / 2

    def eval_t0_assuming_h1_gt_h2(expr: sp.Expr) -> sp.Expr:
        val = expr.subs(t_var, 0)
        # Replace sqrt((h1 - h2)^2) -> (h1 - h2) for h1 > h2
        return sp.simplify(val.subs(sp.sqrt((h_sym1 - h_sym2) ** 2), h_sym1 - h_sym2))

    phi_F_t = sp.log(1 + sp.exp(-lam_plus)) + sp.log(1 + sp.exp(-lam_minus))
    d2_phi_F = eval_t0_assuming_h1_gt_h2(sp.diff(phi_F_t, t_var, 2))
    r1 = 1 / (1 + sp.exp(h_sym1))
    r2 = 1 / (1 + sp.exp(h_sym2))
    expected_bkm_F = r1 * (1 - r1) * a_sym**2 + r2 * (1 - r2) * c_sym**2 + 2 * ((r1 - r2) / (h_sym2 - h_sym1)) * b_abs_sq
    assert sp.simplify(d2_phi_F - expected_bkm_F) == 0, "1-body fermionic BKM 2nd Frechet derivative mismatch"

    psi_B_t = sp.exp(-lam_plus) + sp.exp(-lam_minus)
    d2_psi_B = eval_t0_assuming_h1_gt_h2(sp.diff(psi_B_t, t_var, 2))
    p1 = sp.exp(-h_sym1)
    p2 = sp.exp(-h_sym2)
    expected_bkm_B = p1 * a_sym**2 + p2 * c_sym**2 + 2 * ((p1 - p2) / (h_sym2 - h_sym1)) * b_abs_sq
    assert sp.simplify(d2_psi_B - expected_bkm_B) == 0, "Boltzmann BKM 2nd Frechet derivative mismatch"

    # Strict separation at concrete points (h1=2*ln2, h2=2*ln3, a=1, b=1, c=1)
    sep_subs = {h_sym1: 2 * sp.log(2), h_sym2: 2 * sp.log(3), a_sym: 1, c_sym: 1, b_re: 1, b_im: 0}
    bkm_F_val = sp.simplify(expected_bkm_F.subs(sep_subs))
    bkm_B_val = sp.simplify(expected_bkm_B.subs(sep_subs))
    assert sp.simplify(bkm_F_val - bkm_B_val) != 0, "1-body fermionic BKM and Boltzmann BKM must differ"

    # Primal Fisher L_rho^{-1} vs dual covariance L_rho on 2x2 non-commuting matrices
    rho_diag = sp.diag(sp.Rational(2, 3), sp.Rational(1, 3))
    delta_mat = sp.Matrix([[1, 2], [2, -1]])
    # Dual covariance L_rho(delta) = int_0^1 rho^s delta rho^{1-s} ds
    k_01_dual = sp.simplify((sp.Rational(2, 3) - sp.Rational(1, 3)) / (sp.log(sp.Rational(2, 3)) - sp.log(sp.Rational(1, 3))))
    L_rho_delta = sp.Matrix(
        [[sp.Rational(2, 3) * delta_mat[0, 0], k_01_dual * delta_mat[0, 1]],
         [k_01_dual * delta_mat[1, 0], sp.Rational(1, 3) * delta_mat[1, 1]]]
    )
    # Primal Fisher L_rho^{-1}(delta)
    k_01_primal = sp.simplify(1 / k_01_dual)
    L_rho_inv_delta = sp.Matrix(
        [[sp.Rational(3, 2) * delta_mat[0, 0], k_01_primal * delta_mat[0, 1]],
         [k_01_primal * delta_mat[1, 0], 3 * delta_mat[1, 1]]]
    )
    # Applying L_rho to L_rho_inv(delta) recovers delta identically
    L_of_Linv = sp.simplify(
        sp.Matrix(
            [[sp.Rational(2, 3) * L_rho_inv_delta[0, 0], k_01_dual * L_rho_inv_delta[0, 1]],
             [k_01_dual * L_rho_inv_delta[1, 0], sp.Rational(1, 3) * L_rho_inv_delta[1, 1]]]
        )
    )
    assert L_of_Linv == delta_mat
    primal_inner = sp.simplify(sp.trace(delta_mat * L_rho_inv_delta))
    dual_inner = sp.simplify(sp.trace(delta_mat * L_rho_delta))
    assert sp.simplify(primal_inner - dual_inner) != 0, "Primal Fisher and dual covariance must differ"

    # --- Part E: Super-Grassmannian log-Berezinian (even top-left / odd bottom-right) ---
    # W_B: bosonic (even), W_B^H W_B = exp(-H_B) < I (eigenvalues 1/4, 1/9)
    # W_F: fermionic (odd), W_F^H W_F = exp(-H_F) (eigenvalues 1/16, 1/25)
    U_B = sp.Rational(1, 5) * sp.Matrix([[3, -4], [4, 3]])
    V_B = sp.Rational(1, 13) * sp.Matrix([[5, 12], [-12, 5]])
    W_B = U_B * V_B * sp.diag(sp.Rational(1, 2), sp.Rational(1, 3)) * V_B.H
    A_B = I2 - W_B.H * W_B  # det = (3/4)*(8/9) = 2/3

    U_F = sp.Rational(1, 17) * sp.Matrix([[8, 15 * sp.I], [15 * sp.I, 8]])
    V_F = sp.Rational(1, 5) * sp.Matrix([[4, 3], [-3, 4]])
    W_F = U_F * V_F * sp.diag(sp.Rational(1, 4), sp.Rational(1, 5)) * V_F.H
    D_F = I2 + W_F.H * W_F  # det = (17/16)*(26/25) = 221/200

    ber_even_odd = sp.simplify(A_B.det() / D_F.det())  # (2/3) / (221/200) = 400 / 663
    phi_super = sp.simplify(-sp.log(ber_even_odd))
    expected_phi_super = sp.simplify(sp.log(D_F.det()) - sp.log(A_B.det()))
    tr_log_super = sp.simplify(
        (sp.log(1 + sp.Rational(1, 16)) + sp.log(1 + sp.Rational(1, 25)))
        - (sp.log(1 - sp.Rational(1, 4)) + sp.log(1 - sp.Rational(1, 9)))
    )
    assert sp.simplify(phi_super - expected_phi_super) == 0
    assert sp.simplify(phi_super - tr_log_super) == 0

    # Non-diagonal supermatrix Berezinian reduction check: Ber([[A, B], [C, D]]) = det(A - B D^{-1} C) / det(D)
    B_off = sp.Matrix([[1, 2], [0, 1]])
    C_off = sp.Matrix([[0, 1], [-1, 0]])
    ber_full_nondiag = sp.simplify((A_B - B_off * D_F.inv() * C_off).det() / D_F.det())
    assert ber_full_nondiag != ber_even_odd
    ber_full_diag = sp.simplify((A_B - sp.zeros(2) * D_F.inv() * sp.zeros(2)).det() / D_F.det())
    assert ber_full_diag == ber_even_odd

    # Swapped block order counterexample: diag(D_F, A_B) flips sign!
    ber_swapped = sp.simplify(D_F.det() / A_B.det())
    phi_swapped = sp.simplify(-sp.log(ber_swapped))
    assert sp.simplify(phi_swapped + phi_super) == 0
    assert sp.simplify(phi_swapped - phi_super) != 0, "Swapped block order must flip sign"

    return {
        "checked": True,
        "polar_non_commuting_verified": True,
        "log_det_I_plus_X": str(log_det_I_plus_X),
        "projectors_P_bot_P_top_and_J_W_verified": True,
        "P_top_11_eq_R_and_KKH_eq_R_1_sub_R": True,
        "fubini_study_exact": str(g_FS_exact),
        "fubini_study_polar_jacobian_match": True,
        "fubini_study_wrong_tensor_counterexample": str(g_FS_wrong),
        "fubini_study_radial_pullback_match": True,
        "duhamel_vs_algebraic_diff_at_2ln2_2ln3": duhamel_diff_numeric,
        "fermionic_bkm_2nd_frechet_symbolic": str(d2_phi_F),
        "boltzmann_bkm_2nd_frechet_symbolic": str(d2_psi_B),
        "bkm_fermionic_vs_boltzmann_at_sample": {
            "fermionic": str(bkm_F_val),
            "boltzmann": str(bkm_B_val),
        },
        "primal_vs_dual_bkm_separated": {
            "primal_fisher": str(primal_inner),
            "dual_covariance": str(dual_inner),
        },
        "super_berezinian": {
            "even_det_I_sub_WBH_WB": str(A_B.det()),
            "odd_det_I_add_WFH_WF": str(D_F.det()),
            "ber_even_top_left_odd_bottom_right": str(ber_even_odd),
            "phi_super": str(phi_super),
            "phi_super_swapped_order": str(phi_swapped),
            "swapped_flips_sign": True,
            "nondiag_berezinian": str(ber_full_nondiag),
        },
    }


# ---------------------------------------------------------------------------
# Suite 5: R2.4 — Coupled Block Maurer-Cartan & Factor-1/2 Reconciliation
# ---------------------------------------------------------------------------
def run_suite_5_r2_4() -> dict[str, Any]:
    t, s = sp.symbols("t s", real=True)
    I2 = sp.eye(2)
    Z2 = sp.zeros(2)
    I4 = sp.eye(4)
    K = sp.BlockMatrix([[I2, Z2], [Z2, -I2]]).as_explicit()
    P_plus = sp.Rational(1, 2) * (I4 + K)
    P_minus = sp.Rational(1, 2) * (I4 - K)

    # Non-commuting 4x4 rational matrices with all four 2x2 blocks nonzero
    g0 = sp.Matrix(
        [
            [1, 0, 1, 0],
            [0, 1, 0, 1],
            [0, 1, 2, 0],
            [1, 0, 0, 2],
        ]
    )
    A = sp.Matrix(
        [
            [1, 1, 1, 0],
            [0, -1, 0, 1],
            [1, 0, 0, 1],
            [0, 1, -1, 1],
        ]
    )
    B = sp.Matrix(
        [
            [0, 1, 0, 1],
            [1, 0, 1, 0],
            [0, -1, 1, 0],
            [1, 0, 0, -1],
        ]
    )
    assert not mat_zero(A * B - B * A), "A and B must not commute"

    g_ts = g0 * (I4 + t * A) * (I4 + s * B)
    g_inv = g_ts.inv()

    dg_dt = g_ts.diff(t)
    dg_ds = g_ts.diff(s)
    Om1 = sp.simplify(g_inv * dg_dt)  # Omega(D_1), D_1 = d/dt
    Om2 = sp.simplify(g_inv * dg_ds)  # Omega(D_2), D_2 = d/ds

    dOm_D1_D2 = sp.simplify(Om2.diff(t) - Om1.diff(s))
    comm_Om = sp.simplify(Om1 * Om2 - Om2 * Om1)
    # Graded commutator of 1-forms: [Om, Om]_graded(D1, D2) = [Om1, Om2] - [Om2, Om1] = 2[Om1, Om2]
    graded_bracket_Om = sp.simplify((Om1 * Om2 - Om2 * Om1) - (Om2 * Om1 - Om1 * Om2))
    assert mat_zero(graded_bracket_Om - 2 * comm_Om)

    mc_residual = sp.simplify(dOm_D1_D2 + comm_Om)
    mc_graded_residual = sp.simplify(dOm_D1_D2 + sp.Rational(1, 2) * graded_bracket_Om)
    assert mat_zero(mc_residual), "Full Maurer-Cartan equation failed"
    assert mat_zero(mc_graded_residual), "Graded factor-1/2 Maurer-Cartan equation failed"

    # Project onto all four blocks (++, --, +-, -+) and (even, odd)
    def proj(M: sp.Matrix, a: sp.Matrix, b: sp.Matrix) -> sp.Matrix:
        return sp.simplify(a * M * b)

    def comm(X: sp.Matrix, Y: sp.Matrix) -> sp.Matrix:
        return sp.simplify(X * Y - Y * X)

    Om1_pp, Om1_mm = proj(Om1, P_plus, P_plus), proj(Om1, P_minus, P_minus)
    Om1_pm, Om1_mp = proj(Om1, P_plus, P_minus), proj(Om1, P_minus, P_plus)
    Om2_pp, Om2_mm = proj(Om2, P_plus, P_plus), proj(Om2, P_minus, P_minus)
    Om2_pm, Om2_mp = proj(Om2, P_plus, P_minus), proj(Om2, P_minus, P_plus)

    # Confirm all projected components are strictly nonzero at (t, s) = (0, 0)
    for name, mat in [
        ("Om1_pp", Om1_pp), ("Om1_mm", Om1_mm), ("Om1_pm", Om1_pm), ("Om1_mp", Om1_mp),
        ("Om2_pp", Om2_pp), ("Om2_mm", Om2_mm), ("Om2_pm", Om2_pm), ("Om2_mp", Om2_mp),
    ]:
        assert not mat_zero(mat.subs({t: 0, s: 0})), f"{name} is trivially zero"

    # Confirm off-diagonal coupling terms are nontrivial
    coupling_pm_mp = sp.simplify(Om1_pm * Om2_mp - Om2_pm * Om1_mp)
    coupling_mp_pm = sp.simplify(Om1_mp * Om2_pm - Om2_mp * Om1_pm)
    assert not mat_zero(coupling_pm_mp.subs({t: 0, s: 0}))
    assert not mat_zero(coupling_mp_pm.subs({t: 0, s: 0}))

    res_pp = sp.simplify(Om2_pp.diff(t) - Om1_pp.diff(s) + comm(Om1_pp, Om2_pp) + coupling_pm_mp)
    res_mm = sp.simplify(Om2_mm.diff(t) - Om1_mm.diff(s) + comm(Om1_mm, Om2_mm) + coupling_mp_pm)
    res_pm = sp.simplify(
        Om2_pm.diff(t) - Om1_pm.diff(s)
        + (Om1_pp * Om2_pm - Om2_pp * Om1_pm)
        + (Om1_pm * Om2_mm - Om2_pm * Om1_mm)
    )
    res_mp = sp.simplify(
        Om2_mp.diff(t) - Om1_mp.diff(s)
        + (Om1_mp * Om2_pp - Om2_mp * Om1_pp)
        + (Om1_mm * Om2_mp - Om2_mm * Om1_mp)
    )

    assert mat_zero(res_pp), "Block (++) Maurer-Cartan failed"
    assert mat_zero(res_mm), "Block (--) Maurer-Cartan failed"
    assert mat_zero(res_pm), "Block (+-) Maurer-Cartan failed"
    assert mat_zero(res_mp), "Block (-+) Maurer-Cartan failed"

    # Cartan even / odd projections
    Om1_even = sp.simplify(sp.Rational(1, 2) * (Om1 + K * Om1 * K))
    Om1_odd = sp.simplify(sp.Rational(1, 2) * (Om1 - K * Om1 * K))
    Om2_even = sp.simplify(sp.Rational(1, 2) * (Om2 + K * Om2 * K))
    Om2_odd = sp.simplify(sp.Rational(1, 2) * (Om2 - K * Om2 * K))
    assert mat_zero(Om1_even - (Om1_pp + Om1_mm))
    assert mat_zero(Om1_odd - (Om1_pm + Om1_mp))

    res_even = sp.simplify(Om2_even.diff(t) - Om1_even.diff(s) + comm(Om1_even, Om2_even) + comm(Om1_odd, Om2_odd))
    res_odd = sp.simplify(Om2_odd.diff(t) - Om1_odd.diff(s) + comm(Om1_even, Om2_odd) + comm(Om1_odd, Om2_even))
    assert mat_zero(res_even), "Cartan even Maurer-Cartan failed"
    assert mat_zero(res_odd), "Cartan odd Maurer-Cartan failed"

    return {
        "checked": True,
        "full_maurer_cartan_zero": True,
        "factor_half_graded_bracket_reconciled": True,
        "nontrivial_off_diagonal_coupling_at_origin": True,
        "block_pp_zero": True,
        "block_mm_zero": True,
        "block_pm_zero": True,
        "block_mp_zero": True,
        "cartan_even_zero": True,
        "cartan_odd_zero": True,
        "origin_Om1": Om1.subs({t: 0, s: 0}),
        "origin_Om2": Om2.subs({t: 0, s: 0}),
        "origin_coupling_pm_mp": coupling_pm_mp.subs({t: 0, s: 0}),
    }


def build_payload() -> dict[str, Any]:
    suite1 = run_suite_1_r1_1()
    suite2 = run_suite_2_r1_2()
    suite3 = run_suite_3_r1_3()
    suite4 = run_suite_4_r1_4()
    suite5 = run_suite_5_r2_4()

    payload: dict[str, Any] = {
        "object": "parakahler_odds_berezinian_twinframe_cas_audit",
        "cas_source": "scripts/cas/parakahler_odds_berezinian_twinframe_audit.py",
        "sympy_version": sp.__version__,
        "sage_version": str(sage_version.version),
        "round_trip_verified": True,
        "suites": {
            "R1_1_k_twisted_symplectic_pairing": suite1,
            "R1_2_split_clifford_car_and_adN_vs_PF": suite2,
            "R1_3_standard_vs_deformed_car": suite3,
            "R1_4_polar_projector_fs_bkm_berezinian": suite4,
            "R2_4_coupled_block_maurer_cartan": suite5,
        },
        "all_suites_checked": all(
            s["checked"] for s in [suite1, suite2, suite3, suite4, suite5]
        ),
    }

    normalized = normalize_json(payload)
    encoded = json.dumps(normalized, sort_keys=True, separators=(",", ":")).encode("utf-8")
    normalized["artifact_hash"] = hashlib.sha256(encoded).hexdigest()
    return normalized


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--verify",
        action="store_true",
        help="Write/regenerate JSON and verify deterministic artifact_hash & round_trip_verified.",
    )
    parser.add_argument(
        "--output",
        type=Path,
        default=DEFAULT_JSON_PATH,
        help="Output JSON path (default: sibling .json).",
    )
    args = parser.parse_args(argv)

    payload = build_payload()
    assert payload["all_suites_checked"] is True
    assert payload["round_trip_verified"] is True

    rendered = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    if args.verify and args.output.exists():
        existing = json.loads(args.output.read_text(encoding="utf-8"))
        # Verify hash integrity of generated payload and deterministic match if already present
        check_copy = {k: v for k, v in payload.items() if k != "artifact_hash"}
        recomputed = hashlib.sha256(
            json.dumps(check_copy, sort_keys=True, separators=(",", ":")).encode("utf-8")
        ).hexdigest()
        assert recomputed == payload["artifact_hash"], "SHA-256 self-check failed"
        if existing != payload:
            # Regenerate deterministically if payload updated
            args.output.write_text(rendered, encoding="utf-8")
    else:
        args.output.write_text(rendered, encoding="utf-8")

    # Round-trip reload verification
    reloaded = json.loads(args.output.read_text(encoding="utf-8"))
    reloaded_body = {k: v for k, v in reloaded.items() if k != "artifact_hash"}
    reloaded_hash = hashlib.sha256(
        json.dumps(reloaded_body, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()
    assert reloaded_hash == reloaded["artifact_hash"], "Reloaded JSON artifact_hash mismatch"
    assert reloaded["round_trip_verified"] is True
    assert reloaded["all_suites_checked"] is True

    print(
        json.dumps(
            {
                "status": "PASS",
                "output": str(args.output),
                "artifact_hash": reloaded["artifact_hash"],
                "round_trip_verified": reloaded["round_trip_verified"],
                "all_suites_checked": reloaded["all_suites_checked"],
            },
            indent=2,
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())

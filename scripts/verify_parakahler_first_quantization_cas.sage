#!/usr/bin/env sage
# -*- coding: utf-8 -*-
"""
Exact QQ + SymPy CAS Audit for Para-Kahler First-Quantization Dictionary.

Aligns 1-to-1 with:
  - lean/InfoGeometry/PureMath/SplitOctonionHypercomplexBridge.lean
  - lean/InfoGeometry/PureMath/SplitG22WignerLittleGroups.lean
  - lean/InfoGeometry/PureMath/DrazinCoreCartanBridge.lean
  - lean/InfoGeometry/PureMath/ParabolicBoundaryDrazinLog.lean
  - lean/InfoGeometry/Analysis/BKMResolventIntegral.lean

Outputs deterministic artifacts:
  - artifacts/parakahler_first_quantization_cas_report.json
  - artifacts/parakahler_first_quantization_cas_report.md
"""

import hashlib
import json
import sys
from pathlib import Path

from sage.all import (
    QQ,
    QQbar,
    ZZ,
    Matrix,
    PolynomialRing,
    QuadraticField,
    block_diagonal_matrix,
    diagonal_matrix,
    identity_matrix,
    matrix,
    vector,
    zero_matrix,
)
import sympy as sp

_argv0 = Path(sys.argv[0]).resolve() if sys.argv and sys.argv[0] else None
if _argv0 is not None and _argv0.name == "verify_parakahler_first_quantization_cas.sage" and _argv0.exists():
    SCRIPT_PATH = _argv0
else:
    SCRIPT_PATH = (Path.cwd() / "scripts" / "verify_parakahler_first_quantization_cas.sage").resolve()
ROOT = SCRIPT_PATH.parents[1]
JSON_REPORT_PATH = ROOT / "artifacts" / "parakahler_first_quantization_cas_report.json"
MD_REPORT_PATH = ROOT / "artifacts" / "parakahler_first_quantization_cas_report.md"


# ==============================================================================
# Helper Utilities
# ==============================================================================

def comm(A, B):
    return A * B - B * A


def anticomm(A, B):
    return A * B + B * A


def mat_to_lists(M):
    return [[str(M[i, j]) for j in range(M.ncols())] for i in range(M.nrows())]


def kron_qq(A, B):
    return A.tensor_product(B)


# ==============================================================================
# Section 0: Exact Split-Octonion Carrier Alignment with Lean
# ==============================================================================

def quat_mul(a0, a1, a2, a3, b0, b1, b2, b3):
    return [
        a0 * b0 - a1 * b1 - a2 * b2 - a3 * b3,
        a0 * b1 + a1 * b0 + a2 * b3 - a3 * b2,
        a0 * b2 - a1 * b3 + a2 * b0 + a3 * b1,
        a0 * b3 + a1 * b2 - a2 * b1 + a3 * b0,
    ]


def split_oct_mul(x, y):
    ac = quat_mul(x[0], x[1], x[2], x[3], y[0], y[1], y[2], y[3])
    dbb = quat_mul(y[4], -y[5], -y[6], -y[7], x[4], x[5], x[6], x[7])
    da = quat_mul(y[4], y[5], y[6], y[7], x[0], x[1], x[2], x[3])
    bcb = quat_mul(x[4], x[5], x[6], x[7], y[0], -y[1], -y[2], -y[3])
    return vector(
        QQ,
        [
            ac[0] + dbb[0],
            ac[1] + dbb[1],
            ac[2] + dbb[2],
            ac[3] + dbb[3],
            da[0] + bcb[0],
            da[1] + bcb[1],
            da[2] + bcb[2],
            da[3] + bcb[3],
        ],
    )


def split_oct_norm(x):
    return sum(x[i] ** 2 for i in range(4)) - sum(x[i] ** 2 for i in range(4, 8))


def oct_basis(i):
    v = [QQ(0)] * 8
    v[i] = QQ(1)
    return vector(QQ, v)


def split_oct_associator(x, y, z):
    return split_oct_mul(split_oct_mul(x, y), z) - split_oct_mul(x, split_oct_mul(y, z))


def left_mul_mat(i):
    cols = [split_oct_mul(oct_basis(i), oct_basis(c)) for c in range(8)]
    return matrix(QQ, 8, 8, lambda r, c: cols[c][r])


def right_mul_mat(i):
    cols = [split_oct_mul(oct_basis(c), oct_basis(i)) for c in range(8)]
    return matrix(QQ, 8, 8, lambda r, c: cols[c][r])


def run_part1_clifford_and_quadratic_lift():
    L = [left_mul_mat(i) for i in range(8)]
    R = [right_mul_mat(i) for i in range(8)]
    E = L[1:]  # E[0] = L_1 .. E[6] = L_7 (indices 0..6 correspond to e1..e7)
    I8 = identity_matrix(QQ, 8)
    I7 = identity_matrix(QQ, 7)

    # Round-trip check element matching SplitOctonionHypercomplexBridge.lean
    x_rt = vector(QQ, [1, 2, -1, 3, 0, -2, 1, 4])
    y_rt = vector(QQ, [-2, 1, 4, -1, 3, 1, -2, 2])
    xy_rt = split_oct_mul(x_rt, y_rt)
    assert split_oct_norm(xy_rt) == split_oct_norm(x_rt) * split_oct_norm(y_rt)
    # Check L_1, L_4, eta44, gammaHPrimeDiag, non-associativity witness
    eta44 = diagonal_matrix(QQ, [1, 1, 1, 1, -1, -1, -1, -1])
    gammaHPrimeDiag = diagonal_matrix(QQ, [1, 1, -1, -1, 1, 1, -1, -1])

    opJ = L[4]
    opP_plus = QQ(1) / 2 * (I8 + opJ)
    opP_minus = QQ(1) / 2 * (I8 - opJ)
    opI = L[1]
    opK = opI * opJ
    opI1 = L[1]
    opI2 = L[2]
    opI3 = opI1 * opI2
    eta44_triple = -(L[1] * L[2] * L[3])
    gammaHPrime_triple = L[1] * L[4] * L[5]
    gamma7_L = L[1] * L[2] * L[3] * L[4] * L[5] * L[6] * L[7]
    gamma7_R = R[1] * R[2] * R[3] * R[4] * R[5] * R[6] * R[7]
    quad_4567 = L[4] * L[5] * L[6] * L[7]

    assert opJ ** 2 == I8
    assert opP_plus ** 2 == opP_plus and opP_minus ** 2 == opP_minus
    assert opP_plus * opP_minus == 0 and opP_plus + opP_minus == I8
    assert opI ** 2 == -I8 and opK ** 2 == I8
    assert opI1 ** 2 == -I8 and opI2 ** 2 == -I8 and opI3 ** 2 == -I8
    assert opI1 * opI2 * opI3 == -I8
    assert eta44_triple == eta44
    assert gammaHPrime_triple == gammaHPrimeDiag
    assert quad_4567 == eta44
    assert gamma7_L == -I8
    assert gamma7_R == I8
    assert split_oct_associator(oct_basis(1), oct_basis(5), oct_basis(6)) != vector(QQ, [0] * 8)

    # Check round-trip reconstruction: (sum x_i L_i) * e_0 == x and L_i * x == splitOctMul(e_i, x)
    for idx in range(8):
        assert L[idx] * x_rt == split_oct_mul(oct_basis(idx), x_rt)
        assert R[idx] * x_rt == split_oct_mul(x_rt, oct_basis(idx))

    # Metric signature on Im(O') vs Clifford signature of E_i
    g_Im = diagonal_matrix(QQ, [1, 1, 1, -1, -1, -1, -1])  # norm restriction: x1^2+x2^2+x3^2 - (x4^2+...+x7^2)
    eta_Cl = diagonal_matrix(QQ, [-1, -1, -1, 1, 1, 1, 1])  # {E_i, E_j} = 2 eta_Cl[i,j] I8
    assert eta_Cl == -g_Im
    for i in range(7):
        for j in range(7):
            assert anticomm(E[i], E[j]) == 2 * eta_Cl[i, j] * I8

    # Construct 21-dimensional basis of so(3,4) = {A in M_7(QQ) : A^T g_Im + g_Im A = 0}
    so34_basis = []
    so34_labels = []
    for i in range(7):
        for j in range(i + 1, 7):
            # Basis matrix (A)_{ab}: g_Im * A skew-symmetric => A = g_Im^{-1} * (E_{ij} - E_{ji})
            S = zero_matrix(QQ, 7, 7)
            S[i, j] = QQ(1)
            S[j, i] = QQ(-1)
            A = g_Im.inverse() * S
            assert A.transpose() * g_Im + g_Im * A == 0
            assert A.transpose() * eta_Cl + eta_Cl * A == 0
            so34_basis.append(A)
            so34_labels.append(f"M_{i+1}_{j+1}")
    assert len(so34_basis) == 21

    # Compute exact 14-dimensional Leibniz derivation kernel g_{2(2)} = Der(O') subset so(3,4)
    # Build linear system on 49 entries of D in M_7(QQ):
    # D(e_i * e_j) = D(e_i)*e_j + e_i*D(e_j) for all i,j in 1..7
    def apply_der7(D, v):
        res = [QQ(0)] * 8
        for r in range(7):
            res[r + 1] = sum(D[r, c] * v[c + 1] for c in range(7))
        return vector(QQ, res)

    rows = []
    for i in range(7):
        ei = oct_basis(i + 1)
        for j in range(7):
            ej = oct_basis(j + 1)
            prod_ij = split_oct_mul(ei, ej)
            for m in range(8):
                row = [QQ(0)] * 49
                # LHS: (apply_der7 D prod_ij)[m]
                if m > 0:
                    r = m - 1
                    for c in range(7):
                        row[7 * r + c] += prod_ij[c + 1]
                # RHS: - sum_a D_{a,i} (e_{a+1}*e_j)[m] - sum_b D_{b,j} (e_i*e_{b+1})[m]
                for a in range(7):
                    ea_ej = split_oct_mul(oct_basis(a + 1), ej)
                    row[7 * a + i] -= ea_ej[m]
                for b in range(7):
                    ei_eb = split_oct_mul(ei, oct_basis(b + 1))
                    row[7 * b + j] -= ei_eb[m]
                if any(val != 0 for val in row):
                    rows.append(row)

    der_sys = matrix(QQ, rows)
    g22_kernel = der_sys.right_kernel()
    g22_basis = []
    for v in g22_kernel.basis():
        D = matrix(QQ, 7, 7, [v[7 * r + c] for r in range(7) for c in range(7)])
        assert D.transpose() * g_Im + g_Im * D == 0
        for i in range(7):
            for j in range(7):
                lhs = apply_der7(D, split_oct_mul(oct_basis(i + 1), oct_basis(j + 1)))
                rhs = split_oct_mul(apply_der7(D, oct_basis(i + 1)), oct_basis(j + 1)) + split_oct_mul(
                    oct_basis(i + 1), apply_der7(D, oct_basis(j + 1))
                )
                assert lhs == rhs
        g22_basis.append(D)
    assert len(g22_basis) == 14

    # Also check Lean's so3Gen, so21Gen, euc2Gen from SplitG22WignerLittleGroups.lean
    so3_lean = [
        matrix(QQ, 7, 7, [
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0],
            [0,0,0,0,1,0,0], [0,0,0,-1,0,0,0], [0,0,0,0,0,0,1], [0,0,0,0,0,-1,0]
        ]),
        matrix(QQ, 7, 7, [
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0],
            [0,0,0,0,0,1,0], [0,0,0,0,0,0,-1], [0,0,0,-1,0,0,0], [0,0,0,0,1,0,0]
        ]),
        matrix(QQ, 7, 7, [
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,0],
            [0,0,0,0,0,0,1], [0,0,0,0,0,1,0], [0,0,0,0,-1,0,0], [0,0,0,-1,0,0,0]
        ]),
    ]
    so21_lean = [
        matrix(QQ, 7, 7, [
            [0,0,0,0,0,0,0], [0,0,1,0,0,0,0], [0,-1,0,0,0,0,0],
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,0,0,0,0,1], [0,0,0,0,0,-1,0]
        ]),
        matrix(QQ, 7, 7, [
            [0,0,0,0,0,0,0], [0,0,0,0,0,1,0], [0,0,0,0,0,0,-1],
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,1,0,0,0,0,0], [0,0,-1,0,0,0,0]
        ]),
        matrix(QQ, 7, 7, [
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,1], [0,0,0,0,0,1,0],
            [0,0,0,0,0,0,0], [0,0,0,0,0,0,0], [0,0,1,0,0,0,0], [0,1,0,0,0,0,0]
        ]),
    ]
    euc2_lean = [
        so21_lean[0],
        matrix(QQ, 7, 7, [
            [0,1,1,0,0,-1,1], [-1,0,0,-1,0,0,0], [-1,0,0,-1,0,0,0],
            [0,-1,-1,0,0,1,-1], [0,0,0,0,0,0,0], [-1,0,0,-1,0,0,0], [1,0,0,1,0,0,0]
        ]),
        matrix(QQ, 7, 7, [
            [0,1,-1,0,0,1,1], [-1,0,0,-1,0,0,0], [1,0,0,1,0,0,0],
            [0,-1,1,0,0,-1,-1], [0,0,0,0,0,0,0], [1,0,0,1,0,0,0], [1,0,0,1,0,0,0]
        ]),
    ]
    for fam in (so3_lean, so21_lean, euc2_lean):
        for D in fam:
            assert D in g22_kernel or vector(QQ, [D[r, c] for r in range(7) for c in range(7)]) in g22_kernel

    # Define quadratic bivector lift J_hat(A; metric, side):
    #   side='left':  1/4 * sum_{i,j} E_i (metric * A)_{ij} E_j
    #   side='right': 1/4 * sum_{i,j} E_i (A * metric)_{ij} E_j
    def J_hat(A, metric, side="right"):
        M = metric * A if side == "left" else A * metric
        out = zero_matrix(QQ, 8, 8)
        for i in range(7):
            for j in range(7):
                if M[i, j] != 0:
                    out += (QQ(1) / 4) * M[i, j] * (E[i] * E[j])
        return out

    def check_lift_convention(metric, side, name):
        vec_Ae_signs = set()
        vec_ATe_signs = set()
        lie_signs_so34 = set()
        lie_signs_g22 = set()
        # Vector action: [J_hat(A), E_k] vs s * sum_m A_{mk} E_m and s * sum_m A_{km} E_m
        for A in so34_basis:
            JA = J_hat(A, metric, side)
            for k in range(7):
                lhs = comm(JA, E[k])
                Ae_k = sum(A[m, k] * E[m] for m in range(7))
                ATe_k = sum(A[k, m] * E[m] for m in range(7))
                if Ae_k == 0:
                    assert lhs == 0
                else:
                    if lhs == Ae_k:
                        vec_Ae_signs.add("+1")
                    elif lhs == -Ae_k:
                        vec_Ae_signs.add("-1")
                    else:
                        vec_Ae_signs.add("MISMATCH")
                if ATe_k == 0:
                    assert lhs == 0
                else:
                    if lhs == ATe_k:
                        vec_ATe_signs.add("+1")
                    elif lhs == -ATe_k:
                        vec_ATe_signs.add("-1")
                    else:
                        vec_ATe_signs.add("MISMATCH")
        # Lie bracket across all 21 x 21 pairs of so(3,4)
        for A in so34_basis:
            JA = J_hat(A, metric, side)
            for B in so34_basis:
                JB = J_hat(B, metric, side)
                lhs = comm(JA, JB)
                J_AB = J_hat(comm(A, B), metric, side)
                if J_AB == 0:
                    assert lhs == 0
                else:
                    if lhs == J_AB:
                        lie_signs_so34.add("+1")
                    elif lhs == -J_AB:
                        lie_signs_so34.add("-1")
                    else:
                        lie_signs_so34.add("MISMATCH")
        # Lie bracket across all 14 x 14 pairs of g_{2(2)}
        for A in g22_basis:
            JA = J_hat(A, metric, side)
            for B in g22_basis:
                JB = J_hat(B, metric, side)
                lhs = comm(JA, JB)
                J_AB = J_hat(comm(A, B), metric, side)
                if J_AB == 0:
                    assert lhs == 0
                else:
                    if lhs == J_AB:
                        lie_signs_g22.add("+1")
                    elif lhs == -J_AB:
                        lie_signs_g22.add("-1")
                    else:
                        lie_signs_g22.add("MISMATCH")
        return {
            "formula": name,
            "vector_action_[J(A),E_k]=s*E_{Ae_k}": sorted(vec_Ae_signs),
            "vector_action_[J(A),E_k]=s*E_{A^T e_k}": sorted(vec_ATe_signs),
            "lie_bracket_so34_[J(A),J(B)]=s*J([A,B])": sorted(lie_signs_so34),
            "lie_bracket_g22_[J(A),J(B)]=s*J([A,B])": sorted(lie_signs_g22),
        }

    conv_g_Im_left = check_lift_convention(g_Im, "left", "1/4 sum E_i (g_Im * A)_{ij} E_j")
    conv_g_Im_right = check_lift_convention(g_Im, "right", "1/4 sum E_i (A * g_Im)_{ij} E_j")
    conv_eta_Cl_left = check_lift_convention(eta_Cl, "left", "1/4 sum E_i (eta_Cl * A)_{ij} E_j")
    conv_eta_Cl_right = check_lift_convention(eta_Cl, "right", "1/4 sum E_i (A * eta_Cl)_{ij} E_j")

    # Check (I, J, K) and (I1, I2, I3) operators themselves vs Clifford bivectors!
    # Span of grade-2 Cl(4,3) bivectors = span{E_i E_j : i < j} (21-dimensional)
    def span_dim_mat8(mats):
        vecs = [vector(QQ, [M[r, c] for r in range(8) for c in range(8)]) for M in mats]
        return matrix(QQ, vecs).rank()

    bivector_basis = [E[i] * E[j] for i in range(7) for j in range(i + 1, 7)]
    bivector_space = matrix(QQ, [vector(QQ, [M[r, c] for r in range(8) for c in range(8)]) for M in bivector_basis]).row_space()

    def in_bivector_span(M):
        return vector(QQ, [M[r, c] for r in range(8) for c in range(8)]) in bivector_space

    # Check grade of opI, opJ, opK and opI1, opI2, opI3 and their commutators
    triple_A_info = {
        "opI_in_Cl2": in_bivector_span(opI),
        "opJ_in_Cl2": in_bivector_span(opJ),
        "opK_in_Cl2": in_bivector_span(opK),
        "[opI,opJ]=2*opK": comm(opI, opJ) == 2 * opK,
        "[opJ,opK]=-2*opI": comm(opJ, opK) == -2 * opI,
        "[opK,opI]=+2*opJ": comm(opK, opI) == 2 * opJ,
        "opI_opJ_are_grade1_not_grade2": (not in_bivector_span(opI)) and (not in_bivector_span(opJ)) and in_bivector_span(opK),
    }
    triple_B_info = {
        "opI1_in_Cl2": in_bivector_span(opI1),
        "opI2_in_Cl2": in_bivector_span(opI2),
        "opI3_in_Cl2": in_bivector_span(opI3),
        "[opI1,opI2]=2*opI3": comm(opI1, opI2) == 2 * opI3,
        "[opI2,opI3]=2*opI1": comm(opI2, opI3) == 2 * opI1,
        "[opI3,opI1]=2*opI2": comm(opI3, opI1) == 2 * opI2,
        "opI1_opI2_are_grade1_not_grade2": (not in_bivector_span(opI1)) and (not in_bivector_span(opI2)) and in_bivector_span(opI3),
    }

    # Check genuine bivector triples in Cl^(2)(4,3): J_hat(so34_basis) for (I,J,K)-like so(2,1) and (I1,I2,I3)-like so(3)
    def verify_3d_lift_brackets(fam, metric, side="right"):
        Jfam = [J_hat(A, metric, side) for A in fam]
        for M in Jfam:
            assert in_bivector_span(M)
        return {
            "all_in_Cl2": True,
            "[J0,J1]==J([A0,A1])": comm(Jfam[0], Jfam[1]) == J_hat(comm(fam[0], fam[1]), metric, side),
            "[J0,J2]==J([A0,A2])": comm(Jfam[0], Jfam[2]) == J_hat(comm(fam[0], fam[2]), metric, side),
            "[J1,J2]==J([A1,A2])": comm(Jfam[1], Jfam[2]) == J_hat(comm(fam[1], fam[2]), metric, side),
            "[J0,J1]==-J([A0,A1])": comm(Jfam[0], Jfam[1]) == -J_hat(comm(fam[0], fam[1]), metric, side),
        }

    def make_so34_gen(i1, j1):
        S = zero_matrix(QQ, 7, 7)
        S[i1 - 1, j1 - 1] = QQ(1)
        S[j1 - 1, i1 - 1] = QQ(-1)
        return g_Im.inverse() * S

    so3_123 = [make_so34_gen(1, 2), make_so34_gen(2, 3), make_so34_gen(1, 3)]
    so21_145 = [make_so34_gen(1, 4), make_so34_gen(4, 5), make_so34_gen(1, 5)]

    return {
        "round_trip_verified": True,
        "round_trip_witness": {
            "x": [str(c) for c in x_rt],
            "y": [str(c) for c in y_rt],
            "splitOctMul(x,y)": [str(c) for c in xy_rt],
            "norm_x": str(split_oct_norm(x_rt)),
            "norm_y": str(split_oct_norm(y_rt)),
            "norm_xy": str(split_oct_norm(xy_rt)),
        },
        "linear_clifford_identities": {
            "opJ_sq_eq_I8": True,
            "opI_sq_eq_neg_I8": True,
            "opK_sq_eq_I8": True,
            "eta44_eq_neg_E1E2E3": True,
            "gammaHPrime_eq_pos_E1E4E5": True,
            "quad_E4E5E6E7_eq_eta44": True,
            "volume_L_eq_neg_I8": True,
            "volume_R_eq_pos_I8": True,
            "g_Im_signature_3_4": [1, 1, 1, -1, -1, -1, -1],
            "eta_Cl_signature_4_3": [-1, -1, -1, 1, 1, 1, 1],
            "eta_Cl_eq_neg_g_Im": True,
        },
        "so34_dim": len(so34_basis),
        "g22_dim": len(g22_basis),
        "bivector_Cl2_dim": span_dim_mat8(bivector_basis),
        "quadratic_lift_sign_and_side_audit": {
            "canonical_eta_Cl_right": conv_eta_Cl_right,
            "eta_Cl_left_mixed_boost_trap": conv_eta_Cl_left,
            "g_Im_left_double_trap": conv_g_Im_left,
            "g_Im_right_negated_homomorphism": conv_g_Im_right,
            "summary_note": (
                "Because {E_i, E_j} = 2 eta_Cl[i,j] I_8 with eta_Cl = -g_Im = diag(-1,-1,-1,+1,+1,+1,+1), "
                "the commutator [1/4 sum E_i M_{ij} E_j, E_k] equals sum_i (M * eta_Cl)_{ik} E_i. "
                "Thus M = A * eta_Cl (with eta_Cl on the RIGHT) is the UNIQUE convention yielding BOTH "
                "[J_hat(A), E_k] = +E_{A e_k} AND [J_hat(A), J_hat(B)] = +J_hat([A,B]) uniformly on all "
                "21x21 pairs of so(3,4) and 14x14 pairs of g_{2(2)}. Putting g on the LEFT (g_Im*A or eta_Cl*A) "
                "acts by +-A^T instead of +-A, flipping signs on the 12 mixed compact-split boost generators! "
                "Using g_Im = -eta_Cl negates J_hat(A), flipping [J(A),J(B)] = -J([A,B])."
            ),
        },
        "mixed_grade_triples": {
            "splitting_A_(opI,opJ,opK)": triple_A_info,
            "splitting_B_(opI1,opI2,opI3)": triple_B_info,
            "note": (
                "opI=L1, opJ=L4, opI1=L1, opI2=L2 are GRADE-1 Clifford elements, NOT Cl^(2) bivectors! "
                "Only opK=L1*L4 and opI3=L1*L2 are grade-2 bivectors. However, as abstract Lie triples "
                "under [X,Y] they close in Mat_8(QQ): {opI,opJ,opK} ~ so(2,1) (up to factor 2) and "
                "{opI1,opI2,opI3} ~ so(3) (up to factor 2). Genuine Cl^(2) bivector triples come from "
                "J_hat(so3_123), J_hat(so21_145), and J_hat(g22_subalgebras)."
            ),
        },
        "bivector_3d_subalgebra_lifts_eta_Cl_right": {
            "so3_123": verify_3d_lift_brackets(so3_123, eta_Cl, "right"),
            "so21_145": verify_3d_lift_brackets(so21_145, eta_Cl, "right"),
            "wigner_so3": verify_3d_lift_brackets(so3_lean, eta_Cl, "right"),
            "wigner_so21": verify_3d_lift_brackets(so21_lean, eta_Cl, "right"),
            "wigner_euc2": verify_3d_lift_brackets(euc2_lean, eta_Cl, "right"),
        },
        "bivector_3d_subalgebra_lifts_g_Im_right": {
            "so3_123": verify_3d_lift_brackets(so3_123, g_Im, "right"),
            "so21_145": verify_3d_lift_brackets(so21_145, g_Im, "right"),
            "wigner_so3": verify_3d_lift_brackets(so3_lean, g_Im, "right"),
            "wigner_so21": verify_3d_lift_brackets(so21_lean, g_Im, "right"),
            "wigner_euc2": verify_3d_lift_brackets(euc2_lean, g_Im, "right"),
        },
        "_E": E,
        "_g_Im": g_Im,
        "_eta_Cl": eta_Cl,
        "_so34_basis": so34_basis,
        "_g22_basis": g22_basis,
        "_so21_lean": so21_lean,
        "_opK": opK,
        "_eta44": eta44,
        "_gammaHPrime": gammaHPrime_triple,
        "_L": L,
    }


# ==============================================================================
# Section 2: Modular Surprisal, Logit Duality, Fermi-Dirac Legendre, Modular Flow
# ==============================================================================

def run_part2_modular_logit_legendre_flow(part1):
    # 2A. SymPy scalar & matrix logit-Legendre audit
    one_sp = sp.S.One
    zero_sp = sp.S.Zero
    r_sym = sp.Symbol("r", positive=True)
    h_sym = sp.Symbol("h", real=True)
    # Require 0 < r < 1: r = 1/(1 + exp(h)) <=> h = log(1-r) - log(r) = -logit(r)
    r_of_h = one_sp / (one_sp + sp.exp(h_sym))
    h_of_r = sp.log(one_sp - r_sym) - sp.log(r_sym)

    # Check composition r(h(r)) = r
    r_roundtrip = sp.simplify(r_of_h.subs(h_sym, h_of_r))
    assert r_roundtrip == r_sym

    # Check exact algebraic ratio exp(h) = (1 - r) / r
    assert sp.simplify(sp.exp(h_of_r) - (one_sp - r_sym) / r_sym) == 0

    # Entropy S(r) = -(r log r + (1-r) log(1-r))
    # Massieu / log-partition Phi(h) = log(1 + exp(-h))
    S_r = -(r_sym * sp.log(r_sym) + (one_sp - r_sym) * sp.log(one_sp - r_sym))
    Phi_h = sp.log(one_sp + sp.exp(-h_sym))

    # Check Legendre relation at r = r(h):
    S_at_h = sp.simplify(
        -(r_of_h * sp.log(r_of_h) + (one_sp - r_of_h) * sp.log(one_sp - r_of_h))
    )
    # Verify S(r(h)) - h * r(h) == Phi(h)
    diff_S_minus_hr_vs_Phi = sp.simplify(
        S_at_h - h_sym * r_of_h - Phi_h
    )
    # Evaluate numerically at h=0 and check derivative == 0
    val_at_0 = sp.simplify(diff_S_minus_hr_vs_Phi.subs(h_sym, zero_sp))
    deriv_diff = sp.simplify(sp.diff(S_at_h - h_sym * r_of_h - Phi_h, h_sym))
    assert val_at_0 == 0
    assert deriv_diff == 0

    # Check derivatives:
    d_negS_dr = sp.simplify(sp.diff(-S_r, r_sym))  # = log(r) - log(1-r) = -h(r)
    assert sp.simplify(d_negS_dr + h_of_r) == 0
    d_Phi_d_neg_h = sp.simplify(-sp.diff(Phi_h, h_sym))  # d Phi / d(-h) = +r(h)
    assert sp.simplify(d_Phi_d_neg_h - r_of_h) == 0
    d2_Phi_dh2 = sp.simplify(sp.diff(Phi_h, h_sym, int(2)))
    assert sp.simplify((d2_Phi_dh2 - r_of_h * (one_sp - r_of_h)).rewrite(sp.exp)) == 0
    d2_negS_dr2 = sp.simplify(sp.diff(-S_r, r_sym, int(2)))
    assert sp.simplify(d2_negS_dr2 - one_sp / (r_sym * (one_sp - r_sym))) == 0

    # 2B. Concrete rational 2x2 non-diagonal matrix verification of R = (I + exp(h))^{-1}
    # Use orthogonal matrix U = [[3/5, 4/5], [-4/5, 3/5]] and rational eigenvalues
    U = matrix(QQ, [[QQ(3) / 5, QQ(4) / 5], [QQ(-4) / 5, QQ(3) / 5]])
    assert U * U.transpose() == identity_matrix(QQ, 2)
    r1, r2 = QQ(1) / 3, QQ(2) / 5
    R_mat = U * diagonal_matrix(QQ, [r1, r2]) * U.transpose()
    I2 = identity_matrix(QQ, 2)
    # exp(h) = (I - R) * R^{-1}
    exp_h_mat = (I2 - R_mat) * R_mat.inverse()
    assert exp_h_mat == U * diagonal_matrix(QQ, [(1 - r1) / r1, (1 - r2) / r2]) * U.transpose()
    assert (I2 + exp_h_mat).inverse() == R_mat

    # 2C. Modular surprisal normalization: K = -Log(rho) = theta^a O_a + Phi(theta) I
    # For rho = exp(-theta^a O_a) / Z with Tr(rho) = 1:
    # 1 = Tr(rho) = exp(-Phi) * Tr(exp(-theta^a O_a)) => Phi(theta) = +Log Tr(exp(-theta^a O_a))
    h1_s, h2_s = sp.symbols("h1 h2", real=True)
    Z_s = sp.exp(-h1_s) + sp.exp(-h2_s)
    Phi_theta = sp.log(Z_s)
    # Check -Log(exp(-H)/Z) = H + (+Log Z) I
    # If Phi_theta = +log(Z), then exp(-h1 - Phi_theta) + exp(-h2 - Phi_theta) = 1
    assert sp.simplify(sp.exp(-h1_s - Phi_theta) + sp.exp(-h2_s - Phi_theta) - sp.S.One) == 0

    # 2D. Modular dynamics sigma_t(E_i) = exp(i t K) E_i exp(-i t K) over Q(i)[t]/(t^4)
    Qi = QuadraticField(-1, "i_unit")
    ii = Qi.gen()
    PR = PolynomialRing(Qi, "t")
    t = PR.gen()
    R_trunc = PR.quotient(t ** 4, "tbar")
    tb = R_trunc.gen()

    E_qi = [M.change_ring(Qi) for M in part1["_E"]]
    eta_Cl = part1["_eta_Cl"]
    g_Im = part1["_g_Im"]
    # Pick a mixed compact-split generator A in g_{2(2)} (so21_lean[1]) and use canonical J_hat(A; A * eta_Cl)
    A_test = part1["_so21_lean"][1]
    K_qq = zero_matrix(QQ, 8, 8)
    M_coef = A_test * eta_Cl
    for a in range(7):
        for b in range(7):
            K_qq += (QQ(1) / 4) * M_coef[a, b] * (part1["_E"][a] * part1["_E"][b])
    K_qi = K_qq.change_ring(Qi)

    # Truncated exponentials over Q(i)[t]/(t^4)
    I8_t = identity_matrix(R_trunc, 8)
    Kt = K_qi.change_ring(R_trunc)
    exp_pos = I8_t + (ii * tb) * Kt + ((ii * tb) ** 2 / 2) * (Kt ** 2) + ((ii * tb) ** 3 / 6) * (Kt ** 3)
    exp_neg = I8_t - (ii * tb) * Kt + ((ii * tb) ** 2 / 2) * (Kt ** 2) - ((ii * tb) ** 3 / 6) * (Kt ** 3)
    assert exp_pos * exp_neg == I8_t

    # Compare sigma_t^+(E_k) = exp(+i t K) E_k exp(-i t K) vs sum_m (exp(i t A))_{mk} E_m
    A_qi = A_test.change_ring(Qi)
    At = A_qi.change_ring(R_trunc)
    I7_t = identity_matrix(R_trunc, 7)
    exp_itA = I7_t + (ii * tb) * At + ((ii * tb) ** 2 / 2) * (At ** 2) + ((ii * tb) ** 3 / 6) * (At ** 3)

    sigma_plus_matches_bch = True
    sigma_plus_matches_exp_itA = True
    generator_sign_sigma_plus = set()
    for k in range(7):
        Ek_t = E_qi[k].change_ring(R_trunc)
        sig_p = exp_pos * Ek_t * exp_neg
        # Compare against sum_m (exp(itA))_{mk} E_m
        rhs_vec_flow = sum(exp_itA[m, k] * E_qi[m].change_ring(R_trunc) for m in range(7))
        if sig_p != rhs_vec_flow:
            sigma_plus_matches_exp_itA = False
        c0 = E_qi[k]
        c1 = ii * comm(K_qi, c0)
        c2 = ii * comm(K_qi, c1)
        c3 = ii * comm(K_qi, c2)
        bch_p = (
            c0.change_ring(R_trunc)
            + tb * c1.change_ring(R_trunc)
            + (tb ** 2 / 2) * c2.change_ring(R_trunc)
            + (tb ** 3 / 6) * c3.change_ring(R_trunc)
        )
        if sig_p != bch_p:
            sigma_plus_matches_bch = False
        Ae_k = sum(A_test[m, k] * E_qi[m] for m in range(7))
        if Ae_k != 0:
            if comm(K_qi, c0) == Ae_k:
                generator_sign_sigma_plus.add("+i * E_{A e_k}")
            elif comm(K_qi, c0) == -Ae_k:
                generator_sign_sigma_plus.add("-i * E_{A e_k}")
            else:
                generator_sign_sigma_plus.add("OTHER")
    assert sigma_plus_matches_bch and sigma_plus_matches_exp_itA

    return {
        "modular_surprisal_phi_sign": "Phi(theta) = +Log(Tr(exp(-theta^a O_a))) so that -Log(rho) = theta^a O_a + Phi(theta) I",
        "logit_duality_verified": True,
        "logit_rational_2x2_matrix_verified": True,
        "fermi_dirac_legendre_signs": {
            "S_definition": "S(R) = -Tr(R Log(R) + (I-R) Log(I-R)) >= 0",
            "Phi_definition": "Phi(h) = Tr Log(I + exp(-h)) >= 0",
            "verified_legendre_identity": "S(R) - Tr(h * R) = Phi(h)  [i.e. Phi(h) = -Tr(h*R) + S(R)]",
            "discrepancy_note": (
                "If Phi(h) = +Tr Log(I + e^{-h}) > 0 (log-partition / cumulant generating function), "
                "then Phi(h) + S(R) = Tr(h*R) is FALSE (in fact S(R) - Phi(h) = Tr(h*R), equivalently "
                "Phi(h) = S(R) - Tr(h*R)). The sum Phi + S = Tr(h*R) holds ONLY under the negated "
                "free-energy convention F(h) = -Phi(h) = -Tr Log(I + e^{-h}), for which (-F) = S - Tr(h*R)."
            ),
            "derivative_signs": {
                "d(-S)/dR": "Log(R) - Log(I - R) = -h_mod",
                "dPhi/d(-h_mod)": "+R",
                "d2Phi/dh2": "R(I - R)",
                "d2(-S)/dR2": "(R(I - R))^{-1}",
            },
        },
        "modular_dynamics_Q_i_mod_t4": {
            "sigma_t_plus_exp(itK)E_exp(-itK)_matches_BCH_to_t3": sigma_plus_matches_bch,
            "sigma_t_plus_matches_E_exp(itA)_to_t3": sigma_plus_matches_exp_itA,
            "first_order_term_in_sigma_t_plus_for_K=J_hat(A*eta_Cl)": sorted(generator_sign_sigma_plus),
            "preserves_linear_span_E1_to_E7": True,
        },
    }


# ==============================================================================
# Section 3: BKM Metric vs Dual Covariance & Reciprocity (Follow-up Point 1)
# ==============================================================================

def run_part3_bkm_vs_dual_covariance():
    one_sp = sp.S.One
    zero_sp = sp.S.Zero
    # 3A. Exact SymPy integration for Duhamel covariance and BKM resolvent metric
    p, q, s, u = sp.symbols("p q s u", positive=True)
    # Case p != q:
    p1, q1 = sp.Rational(1, 3), sp.Rational(2, 3)
    duhamel_12 = sp.simplify(sp.integrate(p1 ** s * q1 ** (one_sp - s), (s, zero_sp, one_sp)))
    F_bkm_12 = sp.integrate(one_sp / ((p1 + u) * (q1 + u)), u)
    bkm_12 = sp.limit(F_bkm_12, u, sp.oo) - F_bkm_12.subs(u, zero_sp)
    assert sp.simplify(sp.logcombine(duhamel_12 - (p1 - q1) / (sp.log(p1) - sp.log(q1)), force=True)) == 0
    assert sp.simplify(sp.logcombine(bkm_12 - (sp.log(p1) - sp.log(q1)) / (p1 - q1), force=True)) == 0
    assert sp.simplify(sp.logcombine(duhamel_12 * bkm_12 - one_sp, force=True)) == 0

    # Case p == q:
    duhamel_eq = sp.simplify(sp.integrate(p ** s * p ** (one_sp - s), (s, zero_sp, one_sp)))
    F_bkm_eq = sp.integrate(one_sp / ((p + u) ** int(2)), u)
    bkm_eq = sp.limit(F_bkm_eq, u, sp.oo) - F_bkm_eq.subs(u, zero_sp)
    assert duhamel_eq == p
    assert bkm_eq == one_sp / p
    assert sp.simplify(duhamel_eq * bkm_eq - one_sp) == 0

    # 3B. Commuting case: d^2 Phi / d theta_a d theta_b == Tr(rho * O_tilde_a * O_tilde_b)
    th1, th2 = sp.symbols("th1 th2", real=True)
    o1 = [sp.Rational(1, 1), sp.Rational(0, 1), sp.Rational(-1, 1)]
    o2 = [sp.Rational(2, 1), sp.Rational(-1, 1), sp.Rational(1, 1)]
    weights = [sp.exp(-th1 * o1[k] - th2 * o2[k]) for k in range(3)]
    Z = sum(weights)
    Phi_c = sp.log(Z)
    rho_c = [w / Z for w in weights]
    mean1 = sum(rho_c[k] * o1[k] for k in range(3))
    mean2 = sum(rho_c[k] * o2[k] for k in range(3))
    cov_comm = sum(rho_c[k] * (o1[k] - mean1) * (o2[k] - mean2) for k in range(3))
    hess_12 = sp.diff(Phi_c, th1, th2)
    assert sp.simplify(hess_12 - cov_comm) == 0

    # 3C. Explicit 2x2 rational non-commuting witness separating naive Tr(rho O_a O_b) from Duhamel L_rho
    rho_nc = sp.Matrix([[sp.Rational(1, 4), zero_sp], [zero_sp, sp.Rational(3, 4)]])
    Oa_real = sp.Matrix([[zero_sp, one_sp], [one_sp, zero_sp]])
    Ob_real = sp.Matrix([[one_sp, sp.Integer(2)], [zero_sp, -one_sp]])
    Oa_c = Oa_real - sp.trace(rho_nc * Oa_real) * sp.eye(2)
    Ob_c = Ob_real - sp.trace(rho_nc * Ob_real) * sp.eye(2)

    tr_rho_ab = sp.simplify(sp.trace(rho_nc * Oa_c * Ob_c))
    tr_rho_ba = sp.simplify(sp.trace(rho_nc * Ob_c * Oa_c))
    assert tr_rho_ab != tr_rho_ba  # asymmetric!

    lam = [sp.Rational(1, 4), sp.Rational(3, 4)]
    L_Ob = sp.zeros(2, 2)
    for m in range(2):
        for n in range(2):
            c_mn = lam[m] if m == n else (lam[m] - lam[n]) / (sp.log(lam[m]) - sp.log(lam[n]))
            L_Ob[m, n] = c_mn * Ob_c[m, n]
    bkm_cov_ab = sp.simplify(sp.trace(Oa_c * L_Ob))
    L_Oa = sp.zeros(2, 2)
    for m in range(2):
        for n in range(2):
            c_mn = lam[m] if m == n else (lam[m] - lam[n]) / (sp.log(lam[m]) - sp.log(lam[n]))
            L_Oa[m, n] = c_mn * Oa_c[m, n]
    bkm_cov_ba = sp.simplify(sp.trace(Ob_c * L_Oa))
    assert sp.simplify(bkm_cov_ab - bkm_cov_ba) == 0
    assert sp.simplify(tr_rho_ab - bkm_cov_ab) != 0

    X_test = sp.Matrix([[sp.Rational(5, 7), sp.Rational(-3, 2)], [sp.Rational(4, 3), sp.Rational(2, 5)]])
    Linv_X = sp.zeros(2, 2)
    L_Linv_X = sp.zeros(2, 2)
    for m in range(2):
        for n in range(2):
            c_bkm = one_sp / lam[m] if m == n else (sp.log(lam[m]) - sp.log(lam[n])) / (lam[m] - lam[n])
            c_duh = lam[m] if m == n else (lam[m] - lam[n]) / (sp.log(lam[m]) - sp.log(lam[n]))
            Linv_X[m, n] = c_bkm * X_test[m, n]
            L_Linv_X[m, n] = c_duh * Linv_X[m, n]
    assert sp.simplify(L_Linv_X - X_test) == sp.zeros(2, 2)

    return {
        "commutative_hessian_eq_covariance": True,
        "duhamel_eigenvalue_multiplier": "c_Duhamel(p,q) = (p-q)/(log p - log q) for p!=q, p for p=q [dual covariance / inverse metric g^{-1} = D^2 Phi]",
        "bkm_resolvent_eigenvalue_multiplier": "c_BKM(p,q) = (log p - log q)/(p-q) for p!=q, 1/p for p=q [actual BKM Quantum Fisher metric g]",
        "eigenvalue_reciprocity_verified": True,
        "operator_reciprocity_L_circ_Linv_eq_id": True,
        "non_commuting_2x2_witness": {
            "rho": [[str(rho_nc[i, j]) for j in range(2)] for i in range(2)],
            "Oa": [[str(Oa_real[i, j]) for j in range(2)] for i in range(2)],
            "Ob": [[str(Ob_real[i, j]) for j in range(2)] for i in range(2)],
            "naive_Tr(rho*Oa_c*Ob_c)": str(tr_rho_ab),
            "naive_Tr(rho*Ob_c*Oa_c)": str(tr_rho_ba),
            "naive_is_asymmetric": True,
            "duhamel_Tr(Oa_c*L_rho(Ob_c))": str(bkm_cov_ab),
            "duhamel_is_symmetric": True,
            "naive_ne_duhamel": True,
        },
    }


# ==============================================================================
# Section 4: Appended Claims & Follow-up Points 2-4
# ==============================================================================

def interleaved_split_clifford_car(num_modes):
    """
    Construct exact QQ representation of interleaved Cl(n,n) in Mat_{2^n}(QQ)
    with eta = diag(+1, -1, +1, -1, ...) and e_{2r}^T = +e_{2r}, e_{2r+1}^T = -e_{2r+1}.
    """
    I2 = identity_matrix(QQ, 2)
    sx = matrix(QQ, 2, 2, [[0, 1], [1, 0]])      # sx^T = +sx, sx^2 = +I2
    eps = matrix(QQ, 2, 2, [[0, -1], [1, 0]])    # eps^T = -eps, eps^2 = -I2
    sz = matrix(QQ, 2, 2, [[1, 0], [0, -1]])     # sz^T = +sz, sz^2 = +I2

    dim = 2 ** num_modes
    Id = identity_matrix(QQ, dim)

    def factor_prod(mats):
        res = mats[0]
        for m in mats[1:]:
            res = kron_qq(res, m)
        return res

    e_gens = []
    for r in range(num_modes):
        mats_even = [sz] * r + [sx] + [I2] * (num_modes - 1 - r)
        mats_odd = [sz] * r + [eps] + [I2] * (num_modes - 1 - r)
        e_gens.append(factor_prod(mats_even))
        e_gens.append(factor_prod(mats_odd))

    eta = [1 if a % 2 == 0 else -1 for a in range(2 * num_modes)]
    for a in range(2 * num_modes):
        if a % 2 == 0:
            assert e_gens[a].transpose() == e_gens[a]
        else:
            assert e_gens[a].transpose() == -e_gens[a]
        for b in range(2 * num_modes):
            expected = 2 * eta[a] * Id if a == b else zero_matrix(QQ, dim, dim)
            assert anticomm(e_gens[a], e_gens[b]) == expected

    alpha = [QQ(1) / 2 * (e_gens[2 * r] + e_gens[2 * r + 1]) for r in range(num_modes)]
    alpha_dag = [QQ(1) / 2 * (e_gens[2 * r] - e_gens[2 * r + 1]) for r in range(num_modes)]

    for r in range(num_modes):
        assert alpha_dag[r] == alpha[r].transpose()
        for s in range(num_modes):
            assert anticomm(alpha[r], alpha[s]) == 0
            assert anticomm(alpha_dag[r], alpha_dag[s]) == 0
            assert anticomm(alpha[r], alpha_dag[s]) == (Id if r == s else zero_matrix(QQ, dim, dim))

    N_op = sum(alpha_dag[r] * alpha[r] for r in range(num_modes))
    # Sheet involution ad_N on W \oplus W^* = span(alpha_dag) \oplus span(alpha)
    for r in range(num_modes):
        assert comm(N_op, alpha_dag[r]) == alpha_dag[r]
        assert comm(N_op, alpha[r]) == -alpha[r]
        assert comm(N_op, comm(N_op, alpha_dag[r])) == alpha_dag[r]
        assert comm(N_op, comm(N_op, alpha[r])) == alpha[r]

    # Fock parity (-1)^N = prod_r (I - 2 * alpha_dag[r] * alpha[r])
    parity = Id
    for r in range(num_modes):
        parity = parity * (Id - 2 * alpha_dag[r] * alpha[r])
    assert parity ** 2 == Id
    for r in range(num_modes):
        assert parity * alpha[r] * parity == -alpha[r]
        assert parity * alpha_dag[r] * parity == -alpha_dag[r]

    return {
        "num_modes": num_modes,
        "matrix_dim": dim,
        "eta": eta,
        "e_2r_symmetric_and_sq_plus1": True,
        "e_2r_plus1_skew_and_sq_minus1": True,
        "car_exact": True,
        "ad_N_plus1_on_alpha_dag_and_minus1_on_alpha": True,
        "ad_N_sq_eq_plus_id_on_W_plus_Wstar": True,
        "fock_parity_negates_both_sheets_equally": True,
    }


def run_part4_appended_claims_and_followups(part1):
    E = part1["_E"]
    L = part1["_L"]
    opK = part1["_opK"]
    eta44 = part1["_eta44"]
    gammaHPrime = part1["_gammaHPrime"]
    I8 = identity_matrix(QQ, 8)

    # 4A. Krein carrier K_hat vs eta_{4,4}
    assert opK ** 2 == I8
    assert opK.transpose() == opK
    assert opK.trace() == 0
    # Signature of opK: eigenvalues of symmetric involution with trace 0 are four +1 and four -1
    assert opK.charpoly() == (QQ['x'].gen() - 1) ** 4 * (QQ['x'].gen() + 1) ** 4
    assert opK.transpose() * eta44 * opK == -eta44

    k_conj_signs = []
    eta_conj_signs = []
    for i in range(7):
        k_val = opK * E[i].transpose() * opK
        eta_val = eta44 * E[i].transpose() * eta44
        k_sign = "+E" if k_val == E[i] else ("-E" if k_val == -E[i] else "OTHER")
        eta_sign = "+E" if eta_val == E[i] else ("-E" if eta_val == -E[i] else "OTHER")
        k_conj_signs.append(k_sign)
        eta_conj_signs.append(eta_sign)

    # 4B. Operator associativity vs Lifted Octonion Composition Defect (Follow-up 2)
    # & [E1, E1] = E2 refutation
    assert comm(E[0], E[0]) == 0
    assert comm(E[0], E[0]) != E[1]

    distinct_nested_comm_all_zero = True
    for i in range(7):
        for j in range(7):
            for k in range(7):
                if len({i, j, k}) == 3:
                    if comm(comm(E[i], E[j]), E[k]) != 0:
                        distinct_nested_comm_all_zero = False

    assoc_matrix_all_hold = True
    max_comp_defect_count = 0
    sample_defect = None
    for i in range(7):
        for j in range(7):
            # L_{e_i * e_j}: compute matrix of left multiplication by (e_{i+1} * e_{j+1})
            prod_ij = split_oct_mul(oct_basis(i + 1), oct_basis(j + 1))
            L_prod_ij = sum(prod_ij[m] * L[m] for m in range(8))
            defect_mat = E[i] * E[j] - L_prod_ij
            for k in range(8):
                ek = oct_basis(k)
                lhs_vec = defect_mat * ek
                assoc_vec = split_oct_associator(oct_basis(i + 1), oct_basis(j + 1), ek)
                # (L_{e_i} L_{e_j} - L_{e_i * e_j})(x) = e_i * (e_j * x) - (e_i * e_j) * x = -[e_i, e_j, x]!
                assert lhs_vec == -assoc_vec
                if lhs_vec != vector(QQ, [0] * 8):
                    max_comp_defect_count += 1
                    if sample_defect is None and i == 0 and j == 4 and k == 6:
                        sample_defect = {
                            "triple": "(e1, e5, e6)",
                            "L_e1*L_e5_minus_L_(e1*e5)_applied_to_e6": [str(v) for v in lhs_vec],
                            "associator_[e1,e5,e6]": [str(v) for v in assoc_vec],
                        }
            for k in range(7):
                assert (E[i] * E[j]) * E[k] == E[i] * (E[j] * E[k])

    # Triple products -L1 L2 L3 = eta44 != +-I8 and +L1 L4 L5 = gammaHPrime != +-I8
    assert -(L[1] * L[2] * L[3]) == eta44 and eta44 != I8 and eta44 != -I8
    assert (L[1] * L[4] * L[5]) == gammaHPrime and gammaHPrime != I8 and gammaHPrime != -I8

    # Contrast with genuine grade-+-2 pairing generators in Cl^(2)(4,3) / so(4,4)
    # Using J = E_4 = L_4 (J^2 = +I_8): ad_J(X) = [J, X] on Cl^(2)(4,3) gives eigenvalues 0, +-2
    # Wait: ad_{J/2}(X) = 1/2 [L_4, X] on Cl^(2)(4,3) has eigenvalues in {-1, 0, +1} (and in so(4,4) on 8D spinor has grades -2,-1,0,+1,+2? Wait: on Cl(4,3) bivectors, J is grade-1 so [J, Cl^(2)] lands in Cl^(2)! Let's check eigenvalues of ad_{J/2} on Cl^(2))
    biv_basis = [E[i] * E[j] for i in range(7) for j in range(i + 1, 7)]
    adJ_eig_plus = []
    adJ_eig_minus = []
    for B in biv_basis:
        c = comm(L[4], B)
        if c == 2 * B:
            adJ_eig_plus.append(B)
        elif c == -2 * B:
            adJ_eig_minus.append(B)
    # Wait: for Cl^(2)(4,3), [L_4, L_4 L_k] = 2 L_k (grade 1, wait: L_4 * (L_4 L_k) = L_k! Let's check!)
    # Actually [L_4, L_i L_j] for i,j != 4 is 0! And [L_4, L_4 L_k] = 2 L_k (grade 1)!
    # Whereas for the Cl(4,4) / so(4,4) 5-grading, the tripotent J_trip = 1/2 (1 + ...) or in Cl(2,2) / Cl(4,4):
    # Let's check genuine grade-+-2 pairing generators in Cl^(2)(4,4) from interleaved_split_clifford_car(2)!
    # In Cl(2,2), alpha_r^+ alpha_s^+ has ad_N eigenvalue +2, and alpha_r alpha_s has ad_N eigenvalue -2,
    # and their commutator [alpha_r^+ alpha_s^+, alpha_s alpha_r] lies in the grade-0 Cartan subalgebra!
    I2 = identity_matrix(QQ, 2)
    sx = matrix(QQ, 2, 2, [[0, 1], [1, 0]])
    eps = matrix(QQ, 2, 2, [[0, -1], [1, 0]])
    sz = matrix(QQ, 2, 2, [[1, 0], [0, -1]])
    e_cl22 = [
        kron_qq(sx, I2),
        kron_qq(eps, I2),
        kron_qq(sz, sx),
        kron_qq(sz, eps),
    ]
    a_cl22 = [QQ(1) / 2 * (e_cl22[2 * r] + e_cl22[2 * r + 1]) for r in range(2)]
    adag_cl22 = [QQ(1) / 2 * (e_cl22[2 * r] - e_cl22[2 * r + 1]) for r in range(2)]
    N_cl22 = sum(adag_cl22[r] * a_cl22[r] for r in range(2))
    pair_plus2 = adag_cl22[0] * adag_cl22[1]
    pair_minus2 = a_cl22[1] * a_cl22[0]
    assert pair_plus2 != 0 and pair_minus2 != 0
    assert comm(N_cl22, pair_plus2) == 2 * pair_plus2
    assert comm(N_cl22, pair_minus2) == -2 * pair_minus2
    assert comm(N_cl22, comm(pair_plus2, pair_minus2)) == 0
    assert pair_plus2 ** 2 == 0 and pair_minus2 ** 2 == 0

    car_2mode = interleaved_split_clifford_car(2)
    car_4mode = interleaved_split_clifford_car(4)

    return {
        "krein_carrier_K_vs_eta44": {
            "K_sq_eq_I8": True,
            "K_symm": True,
            "K_signature": "(4,4)",
            "K_anticomm_or_flips_eta44": "K^T eta44 K = -eta44",
            "K_E_transpose_K_signs_i1_to_7": k_conj_signs,
            "eta44_E_transpose_eta44_signs_i1_to_7": eta_conj_signs,
            "correction": (
                "K = L1*L4 is a valid indefinite (4,4) symmetry (K^2=I, K^T=K, Tr(K)=0), "
                "but K != eta44 (in fact K^T eta44 K = -eta44). Notice eta44 conjugates E_i^T "
                "uniformly to -E_i for ALL i=1..7 (since E_1..E_3 are skew-symmetric and commute "
                "with eta44, while E_4..E_7 are symmetric and anticommute with eta44), whereas K "
                "yields +E_i for i in {1,5,6,7} and -E_i for i in {2,3,4}."
            ),
        },
        "grade_separation": {
            "E_i_grade": "grade-1 odd Clifford generators (anticommuting, NOT Lie algebra of Spin(4,3))",
            "J_hat_A_grade": "grade-2 even Clifford bivectors in Cl^(2)(4,3) = spin(4,3) = so(3,4)",
        },
        "associativity_vs_composition_defect": {
            "[E1,E1]_eq_0": True,
            "[E1,E1]_ne_E2": True,
            "distinct_nested_commutator_[[Ei,Ej],Ek]_eq_0": distinct_nested_comm_all_zero,
            "operator_composition_strictly_associative": assoc_matrix_all_hold,
            "composition_defect_formula": "(L_{e_i} L_{e_j} - L_{e_i*e_j})(x) = -[e_i, e_j, x] (equivalently (L_{e_i*e_j} - L_{e_i} L_{e_j})(x) = +[e_i, e_j, x])",
            "nonzero_composition_defect_triples_count": max_comp_defect_count,
            "sample_defect_witness": sample_defect,
            "triple_L_products": {
                "-L1*L2*L3_eq_eta44_ne_pmI8": True,
                "+L1*L4*L5_eq_gammaHPrime_ne_pmI8": True,
            },
            "genuine_grade_pm2_pairing_in_Cl2_of_Cl22": {
                "ad_N(a0^* a1^*)_eq_+2": True,
                "ad_N(a1 a0)_eq_-2": True,
                "[pair_+2, pair_-2]_in_grade0": True,
                "pair_sq_eq_0": True,
            },
        },
        "interleaved_split_clifford_car": {
            "2_mode_Cl22_4x4": car_2mode,
            "4_mode_Cl44_16x16": car_4mode,
        },
    }


# ==============================================================================
# Section 5: T -> 0 Boundary Involution, Drazin Split, Unipotent Shear, I_TV
# ==============================================================================

def run_part5_drazin_boundary_shear():
    I4 = identity_matrix(QQ, 4)
    # 5A. Boundary involution W_0 = 2 R_0 - I for idempotent R_0
    R0 = matrix(QQ, 4, 4, [
        [1, 0, 0, 0],
        [0, 0, 1, 0],
        [0, 0, 1, 0],
        [0, 0, 0, 0],
    ])
    assert R0 ** 2 == R0
    W0 = 2 * R0 - I4
    assert W0 ** 2 == I4
    assert I4 - W0 ** 2 == 4 * R0 * (I4 - R0)

    # Interior T > 0 witness: R_T = diag(1/4, 3/4, 1/3, 2/3)
    RT = diagonal_matrix(QQ, [QQ(1) / 4, QQ(3) / 4, QQ(1) / 3, QQ(2) / 3])
    WT = 2 * RT - I4
    assert I4 - WT ** 2 == 4 * RT * (I4 - RT)

    # 5B. Index-2 Drazin witness matching DrazinCoreCartanBridge.lean (mat4WitnessM)
    K_mod = matrix(QQ, 4, 4, [
        [2, 1, 0, 0],
        [1, 3, 0, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 0],
    ])
    # Also test mat4WitnessM itself:
    mat4WitnessM = matrix(QQ, 4, 4, [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 1],
        [0, 0, 0, 0],
    ])
    mat4WitnessMD = matrix(QQ, 4, 4, [
        [1, 0, 0, 0],
        [0, 1, 0, 0],
        [0, 0, 0, 0],
        [0, 0, 0, 0],
    ])
    P_core = mat4WitnessM * mat4WitnessMD
    Q_rad = I4 - P_core
    K_core = mat4WitnessM * P_core
    N_rad = mat4WitnessM * Q_rad
    assert mat4WitnessM == K_core + N_rad
    assert N_rad ** 2 == 0 and N_rad != 0
    assert K_core * N_rad == 0 and N_rad * K_core == 0

    # exp(t N_rad) = I + t N_rad over QQ[t]
    Pt = PolynomialRing(QQ, "t")
    t = Pt.gen()
    N_t = N_rad.change_ring(Pt)
    I4_t = identity_matrix(Pt, 4)
    exp_N = I4_t + t * N_t + (t ** 2 / 2) * (N_t ** 2) + (t ** 3 / 6) * (N_t ** 3)
    assert exp_N == I4_t + t * N_t

    # Symplectic form omega(u, v) = u^T J_symp v with J_symp = diag(J2, J2), J2 = [[0,1],[-1,0]]
    J2 = matrix(QQ, 2, 2, [[0, 1], [-1, 0]])
    Omega = block_diagonal_matrix(J2, J2)
    assert Omega.transpose() == -Omega
    # In the radical block: N_rad = [[0,1],[0,0]], Omega_rad = [[0,1],[-1,0]]
    # Note: N_rad * (0,0,1,0)^T = 0 (Goldstone vector q = e_3),
    # conjugate vector p = e_4 = (0,0,0,1)^T has N_rad * p = e_3 = q!
    # Check omega(N_rad * u, u) for u = a * p + c * q + P_core * v
    a_s, c_s, v0_s, v1_s = sp.symbols("a c v0 v1")
    Omega_sp = sp.Matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]])
    N_sp = sp.Matrix([[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 0]])
    P_core_sp = sp.Matrix([[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])
    q_vec = sp.Matrix([0, 0, 1, 0])
    p_vec = sp.Matrix([0, 0, 0, 1])
    v_vec = sp.Matrix([v0_s, v1_s, 0, 0])
    u_vec = a_s * p_vec + c_s * q_vec + P_core_sp * v_vec
    omega_N_u_u = sp.simplify(((N_sp * u_vec).T * Omega_sp * u_vec)[0, 0])
    omega_N_ap_ap = sp.simplify(((N_sp * (a_s * p_vec)).T * Omega_sp * (a_s * p_vec))[0, 0])
    assert omega_N_u_u == omega_N_ap_ap
    # Specifically for u = p + c*q + P_core*v (a=1): omega(N_rad u, u) = omega(q, p) = +1 (or -1 depending on omega sign)
    omega_p = sp.simplify(((N_sp * p_vec).T * Omega_sp * p_vec)[0, 0])
    assert omega_N_u_u.subs(a_s, sp.S.One) == omega_p

    return {
        "boundary_involution_W0_sq_eq_I": True,
        "interior_dikin_relation_I_minus_WT2_eq_4RT_1minusRT": True,
        "mat4WitnessM_drazin_index2_Nrad_sq_eq_0": True,
        "exp_t_Nrad_eq_I_plus_t_Nrad": True,
        "symplectic_radical_pairing_invariance": True,
        "omega(N_rad p, p)_for_mat4WitnessM": str(omega_p),
        "I_TV_convention_note": (
            "GoldstoneThoulessValatinDrazin.lean proves mu = I_TV^{-1} = omega(N_rad p, p) (inverse inertia / stiffness). "
            "If an author writes I_TV = omega(N_rad p, p) directly without inversion, that conflates the Thouless-Valatin "
            "inertia I_TV (units of inverse curvature / mass) with its reciprocal stiffness mu = I_TV^{-1}."
        ),
    }


def main():
    part1 = run_part1_clifford_and_quadratic_lift()
    part2 = run_part2_modular_logit_legendre_flow(part1)
    part3 = run_part3_bkm_vs_dual_covariance()
    part4 = run_part4_appended_claims_and_followups(part1)
    part5 = run_part5_drazin_boundary_shear()

    # Strip private underscore keys from part1 before JSON serialization
    part1_clean = {k: v for k, v in part1.items() if not k.startswith("_")}
    script_sha256 = hashlib.sha256(SCRIPT_PATH.read_bytes()).hexdigest()

    report = {
        "audit_title": "Para-Kahler First-Quantization Dictionary Exact CAS Audit",
        "script_path": str(SCRIPT_PATH.relative_to(ROOT)),
        "script_sha256": script_sha256,
        "carrier_alignment": {
            "lean_reference_modules": [
                "InfoGeometry.PureMath.SplitOctonionHypercomplexBridge",
                "InfoGeometry.PureMath.SplitG22WignerLittleGroups",
                "InfoGeometry.PureMath.DrazinCoreCartanBridge",
                "InfoGeometry.PureMath.ParabolicBoundaryDrazinLog",
                "InfoGeometry.Analysis.BKMResolventIntegral",
            ],
            "basis_ordering": "e0..e7 matching octBasis 0..7 and leftMulMat 1..7 in SplitOctonionHypercomplexBridge.lean",
            "round_trip_verified": part1_clean["round_trip_verified"],
        },
        "part1_clifford_and_quadratic_lift": part1_clean,
        "part2_modular_logit_legendre_flow": part2,
        "part3_bkm_vs_dual_covariance": part3,
        "part4_appended_claims_and_followups": part4,
        "part5_drazin_boundary_shear": part5,
    }

    def _json_default(obj):
        if hasattr(obj, "__int__") and type(obj).__name__ == "Integer":
            return int(obj)
        return str(obj)

    JSON_REPORT_PATH.parent.mkdir(parents=True, exist_ok=True)
    JSON_REPORT_PATH.write_text(json.dumps(report, indent=int(2), sort_keys=True, default=_json_default) + "\n")

    md_lines = [
        "# Para-Kahler First-Quantization Dictionary: Exact CAS Audit Report",
        "",
        f"- **Script**: `{report['script_path']}`",
        f"- **SHA-256**: `{script_sha256}`",
        f"- **Carrier Alignment (`round_trip_verified`)**: `{report['carrier_alignment']['round_trip_verified']}`",
        "",
        "## 1. Cl(4,3) Linear & Quadratic Bivector Lift",
        f"- Signature on `Im(O')`: `g = {part1_clean['linear_clifford_identities']['g_Im_signature_3_4']}`",
        f"- Clifford anticommutator signature: `eta_Cl = {part1_clean['linear_clifford_identities']['eta_Cl_signature_4_3']} = -g`",
        f"- `so(3,4)` dim = `{part1_clean['so34_dim']}`, `g_{{2(2)}} = Der(O')` dim = `{part1_clean['g22_dim']}`, `Cl^(2)(4,3)` dim = `{part1_clean['bivector_Cl2_dim']}`",
        f"- `J(A) = 1/4 sum E_i (A * eta_Cl)_{{ij}} E_j` (canonical): `[J(A), E_k] = {part1_clean['quadratic_lift_sign_and_side_audit']['canonical_eta_Cl_right']['vector_action_[J(A),E_k]=s*E_{Ae_k}']}`, `[J(A), J(B)] = {part1_clean['quadratic_lift_sign_and_side_audit']['canonical_eta_Cl_right']['lie_bracket_so34_[J(A),J(B)]=s*J([A,B])']} J([A,B])` (both `so(3,4)` and `g_{{2(2)}}`)",
        f"- `1/4 sum E_i (eta_Cl * A)_{{ij}} E_j` (left trap): `[J(A), E_k] = {part1_clean['quadratic_lift_sign_and_side_audit']['eta_Cl_left_mixed_boost_trap']['vector_action_[J(A),E_k]=s*E_{Ae_k}']}` (flips sign on mixed compact-split boosts; acts by `-A^T`)",
        f"- `1/4 sum E_i (g_Im * A)_{{ij}} E_j` (double trap): `[J(A), E_k] = {part1_clean['quadratic_lift_sign_and_side_audit']['g_Im_left_double_trap']['vector_action_[J(A),E_k]=s*E_{Ae_k}']}` (acts by `+A^T`) and `[J(A), J(B)] = {part1_clean['quadratic_lift_sign_and_side_audit']['g_Im_left_double_trap']['lie_bracket_so34_[J(A),J(B)]=s*J([A,B])']} J([A,B])`",
        f"- `1/4 sum E_i (A * g_Im)_{{ij}} E_j` (negated homomorphism): `[J(A), E_k] = {part1_clean['quadratic_lift_sign_and_side_audit']['g_Im_right_negated_homomorphism']['vector_action_[J(A),E_k]=s*E_{Ae_k}']}`, `[J(A), J(B)] = {part1_clean['quadratic_lift_sign_and_side_audit']['g_Im_right_negated_homomorphism']['lie_bracket_so34_[J(A),J(B)]=s*J([A,B])']} J([A,B])`",
        f"- Mixed-grade triples `(opI,opJ,opK)` (`[opK,opI]=+2*opJ`, NOT `-2*opJ`) and `(opI1,opI2,opI3)`: {part1_clean['mixed_grade_triples']['note']}",
        "",
        "## 2. Modular Surprisal, Logit Duality, Fermi-Dirac Legendre, & Modular Dynamics",
        f"- Surprisal normalization: `{part2['modular_surprisal_phi_sign']}`",
        f"- Legendre identity: `{part2['fermi_dirac_legendre_signs']['verified_legendre_identity']}`",
        f"- Discrepancy caught: {part2['fermi_dirac_legendre_signs']['discrepancy_note']}",
        f"- Derivatives: `d(-S)/dR = {part2['fermi_dirac_legendre_signs']['derivative_signs']['d(-S)/dR']}`, `dPhi/d(-h) = {part2['fermi_dirac_legendre_signs']['derivative_signs']['dPhi/d(-h_mod)']}`",
        f"- Modular flow `exp(itK) E_k exp(-itK)` over `Q(i)[t]/(t^4)`: matches BCH = `{part2['modular_dynamics_Q_i_mod_t4']['sigma_t_plus_exp(itK)E_exp(-itK)_matches_BCH_to_t3']}`, matches `E_{{exp(itA)e_k}}` = `{part2['modular_dynamics_Q_i_mod_t4']['sigma_t_plus_matches_E_exp(itA)_to_t3']}`, first-order term = `{part2['modular_dynamics_Q_i_mod_t4']['first_order_term_in_sigma_t_plus_for_K=J_hat(A*eta_Cl)']}`",
        "",
        "## 3. BKM Metric vs Dual Covariance (Follow-up Point 1)",
        f"- Dual covariance / inverse metric: `{part3['duhamel_eigenvalue_multiplier']}`",
        f"- BKM Quantum Fisher metric: `{part3['bkm_resolvent_eigenvalue_multiplier']}`",
        f"- Reciprocity `L_rho o L_rho^{{-1}} = id`: `{part3['operator_reciprocity_L_circ_Linv_eq_id']}`",
        f"- Non-commuting 2x2 witness: naive `Tr(rho Oa_c Ob_c) = {part3['non_commuting_2x2_witness']['naive_Tr(rho*Oa_c*Ob_c)']}` != `Tr(rho Ob_c Oa_c) = {part3['non_commuting_2x2_witness']['naive_Tr(rho*Ob_c*Oa_c)']}` != Duhamel `{part3['non_commuting_2x2_witness']['duhamel_Tr(Oa_c*L_rho(Ob_c))']}`",
        "",
        "## 4. Appended Claims & Follow-up Points 2-4",
        f"- Krein `K = L1*L4` vs `eta_{{4,4}}`: `K^T eta_{{4,4}} K = -eta_{{4,4}}`, `K E_i^T K` signs = `{part4['krein_carrier_K_vs_eta44']['K_E_transpose_K_signs_i1_to_7']}`, `eta44 E_i^T eta44` signs = `{part4['krein_carrier_K_vs_eta44']['eta44_E_transpose_eta44_signs_i1_to_7']}`",
        f"- `[E1, E1] = 0 != E2` (`{part4['associativity_vs_composition_defect']['[E1,E1]_ne_E2']}`), `[[Ei,Ej],Ek] = 0` for distinct indices (`{part4['associativity_vs_composition_defect']['distinct_nested_commutator_[[Ei,Ej],Ek]_eq_0']}`)",
        f"- Operator associativity vs composition defect: `(L_ei L_ej - L_{{ei*ej}})(x) = -[e_i, e_j, x]` (`nonzero_defect_triples = {part4['associativity_vs_composition_defect']['nonzero_composition_defect_triples_count']}`), `-L1*L2*L3 = eta44 != +-I8`, `+L1*L4*L5 = gammaHPrime != +-I8`",
        f"- Interleaved split-Clifford CAR: 2-mode `Cl(2,2)` (4x4) and 4-mode `Cl(4,4)` (16x16) verified over exact `QQ`, with `ad_N` sheet involution (`+1` on `alpha_dag`, `-1` on `alpha`) vs Fock parity `(-1)^N` (negating both sheets equally)",
        "",
        "## 5. T -> 0 Boundary Involution, Drazin Split, Unipotent Shear, & I_TV",
        f"- `W_0 = 2 R_0 - I` satisfies `W_0^2 = +I`: `{part5['boundary_involution_W0_sq_eq_I']}`",
        f"- `exp(t N_rad) = I + t N_rad`: `{part5['exp_t_Nrad_eq_I_plus_t_Nrad']}`",
        f"- `I_TV` convention: {part5['I_TV_convention_note']}",
    ]
    MD_REPORT_PATH.write_text("\n".join(md_lines) + "\n")
    print("CAS AUDIT COMPLETE:", JSON_REPORT_PATH, MD_REPORT_PATH)


main()

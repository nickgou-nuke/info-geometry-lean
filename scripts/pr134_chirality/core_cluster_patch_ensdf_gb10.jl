# core_cluster_patch_ensdf_gb10.jl
# Stage 5: Published 134Pr experimental & theoretical benchmark tables
# (Petrache et al. NPA 1996, Frauendorf & Meng NPA 1997, Starosta et al. PRL 2001,
# Tonev et al. PRL 96, 052501 (2006), ENSDF 134Pr Nucl. Data Sheets 103, 1 (2004)),
# 5-graded single-vs-pair transfer chain CAR operator identity verification,
# ChP/D2 electromagnetic selection rule checks, and structured CPC certification summary.
#
# Lean contract:
#   - InfoGeometry.Nuclear.FiveGradedTransferObservables
#     (single_transfer_chain_eq_pair_transfer, transfer_grade_zero_conservation,
#      chiral_bm1_be2_staggering_selection)

module CoreClusterPatchENSDFGB10

using LinearAlgebra
using Printf

export ENSDFLevelBenchmark,
       BenchmarkComparisonRow,
       TransferVerificationResult,
       Stage5Result,
       ENSDF_PR134_BENCHMARKS,
       THEORY_LITERATURE_REFS,
       build_jordan_wigner_car,
       verify_five_graded_transfer_identity,
       verify_chp_d2_selection_rules,
       compare_with_ensdf_benchmarks,
       run_stage5_certification

struct ENSDFLevelBenchmark
    spin::Int
    E_band1_rel_keV::Float64     # relative to 8- isomer bandhead +Y (440.1+Y = 9+)
    E_band2_rel_keV::Float64     # NaN if unobserved in ENSDF
    dE_exp_keV::Float64          # E_band2 - E_band1 (NaN if unobserved)
    BM1_over_BE2_band1_exp::Float64  # extracted from ENSDF E_gamma, I_gamma (pure M1 limit)
    tonev_bm1_be2_stagger_note::String
end

struct BenchmarkComparisonRow
    spin::Int
    E1_rel_MeV::Float64
    E2_rel_MeV::Float64
    dE_prm_keV::Float64
    dE_gcm_keV::Float64
    dE_exp_keV::Float64
    BM1_BE2_prm_1::Float64
    BM1_BE2_prm_2::Float64
    BM1_BE2_gcm_1::Float64
    BM1_BE2_exp_1::Float64
    BE2_1_over_2_prm::Float64
    BE2_1_over_2_gcm::Float64
end

struct TransferVerificationResult
    n_modes_per_species::Int
    fock_dim::Int
    max_car_anticomm_err::Float64
    max_single_pair_chain_err::Float64
    max_number_comm_err::Float64
    chp_same_sector_vanishing_err::Float64
    chp_opposite_sector_nonzero::Bool
end

struct Stage5Result
    transfer_verif::TransferVerificationResult
    comparison_table::Vector{BenchmarkComparisonRow}
    chiral_window_max_dE_prm_keV::Float64
    chiral_window_max_dE_gcm_keV::Float64
    chiral_window_min_abs_dE_exp_keV::Float64
    bm1_be2_staggering_alternates::Bool
    tonev_be2_band1_gt_band2_in_cw::Bool
    mean_be2_ratio_cw_prm::Float64
    mean_be2_ratio_cw_gcm::Float64
    cpc_summary_lines::Vector{String}
    runtime_sec::Float64
end

# NNDC ENSDF 134Pr (A. A. Sonzogni, Nucl. Data Sheets 103, 1 (2004)),
# Petrache et al. (NPA 597, 106 (1996)), Starosta et al. (PRL 86, 971 (2001)),
# Tonev et al. (PRL 96, 052501 (2006)).
# Note: B(M1)/B(E2) = 0.697 * E_gamma(E2)^5 / E_gamma(M1)^3 * (I_gamma(M1)/I_gamma(E2))
# evaluated in MeV from ENSDF adopted (E_gamma, I_gamma) in the pure M1 (delta ~ 0) limit.
const ENSDF_PR134_BENCHMARKS = [
    ENSDFLevelBenchmark(9,   440.1,  NaN,    NaN,    NaN,  "Bandhead 9+ of pi h11/2 x nu h11/2^-1"),
    ENSDFLevelBenchmark(10,  611.0,  NaN,    NaN,    NaN,  "171.0 keV M1 to 9+"),
    ENSDFLevelBenchmark(11,  898.1, 1235.3, 337.2,  6.57,  "287.4(100) M1 / 458.1(9) E2"),
    ENSDFLevelBenchmark(12, 1204.3, 1518.3, 314.0,  NaN,   "Reassigned 12+ in Starosta PRL 2001 / Tonev PRL 2006"),
    ENSDFLevelBenchmark(13, 1620.7, 1841.8, 221.1,  4.62,  "Chiral window onset; 416.2(100) / 722.4(41.2)"),
    ENSDFLevelBenchmark(14, 2016.1, 2178.8, 162.7,  3.63,  "Chiral window; 395.3(91.7) / 811.5(100)"),
    ENSDFLevelBenchmark(15, 2511.1, 2547.6,  36.5,  2.72,  "Near-degenerate 36.5 keV doublet minimum (Starosta/Tonev)"),
    ENSDFLevelBenchmark(16, 2991.7, 2947.1, -44.6,  2.01,  "Band crossing dE=-44.6 keV; Tonev B(E2)_1 > B(E2)_2"),
    ENSDFLevelBenchmark(17, 3537.9, 3419.1,-118.8,  2.42,  "Odd-even staggering onset above crossing"),
    ENSDFLevelBenchmark(18, 4058.7, 3885.1,-173.6,  1.69,  "520.8(24.8) / 1067.0(100)"),
    ENSDFLevelBenchmark(19, 4597.8, NaN,    NaN,    3.55,  "539(59.6) / 1059.8(100)"),
    ENSDFLevelBenchmark(20, 5097.0, 4969.9,-127.1,  2.94,  "499.3(43.3) / 1038.5(100)"),
]

const THEORY_LITERATURE_REFS = (
    petrache_1996 = "C. M. Petrache et al., Nucl. Phys. A 597, 106 (1996) — discovery of 134Pr pi h11/2 x nu h11/2 doublet bands",
    frauendorf_meng_1997 = "S. Frauendorf and J. Meng, Nucl. Phys. A 617, 131 (1997) — triaxial tilted-axis cranking & PRM chirality prediction",
    starosta_2001 = "K. Starosta et al., Phys. Rev. Lett. 86, 971 (2001) — chiral doublet bands in N=75 isotones (134Pr dE ~ 36 keV at 15+)",
    tonev_2006 = "D. Tonev et al., Phys. Rev. Lett. 96, 052501 (2006) — 134Pr lifetimes, B(M1)/B(E2) staggering, Band 1 vs Band 2 B(E2) test",
    ensdf_2004 = "A. A. Sonzogni, Nucl. Data Sheets 103, 1 (2004) — ENSDF Adopted Levels, Gammas for 134Pr",
)

"""
    build_jordan_wigner_car(n_modes::Int)

Constructs concrete matrix representations of fermionic creation/annihilation
operators (a_p, a_p^dag) for `n_modes` orbitals in the 2^n_modes Fock space
via exact Jordan-Wigner strings.
"""
function build_jordan_wigner_car(n_modes::Int)
    dim = 1 << n_modes
    sz = [1.0 0.0; 0.0 -1.0]
    id2 = [1.0 0.0; 0.0 1.0]
    sp = [0.0 1.0; 0.0 0.0] # |0><1| = annihilation in |0>=empty, |1>=occupied
    sm = [0.0 0.0; 1.0 0.0] # |1><0| = creation

    a_ops = Vector{Matrix{Float64}}(undef, n_modes)
    adag_ops = Vector{Matrix{Float64}}(undef, n_modes)

    for k in 1:n_modes
        op_a = [1.0;;]
        op_adag = [1.0;;]
        for j in 1:n_modes
            if j < k
                op_a = kron(op_a, sz)
                op_adag = kron(op_adag, sz)
            elseif j == k
                op_a = kron(op_a, sp)
                op_adag = kron(op_adag, sm)
            else
                op_a = kron(op_a, id2)
                op_adag = kron(op_adag, id2)
            end
        end
        a_ops[k] = op_a
        adag_ops[k] = op_adag
    end
    return (a=a_ops, adag=adag_ops, dim=dim)
end

"""
    verify_five_graded_transfer_identity(; m_modes=3)

Verifies the Stage-5 CAR operator identities in `QuasiparticleCAR (m + m)` Fock space
(dimension 2^(2m)):
1. Canonical anticommutation {a_p, a_q} = 0, {a_p, a_q^dag} = delta_{pq} I.
2. Exact 5-graded single-vs-pair transfer chain identity for ALL i, j in 1..m:
     (a^dag_{i,+} a_{j,+})(a^dag_{i,-} a_{j,-}) == (a^dag_{i,+} a^dag_{i,-})(a_{j,-} a_{j,+}) = P^dag_i P_j.
3. Total fermion number conservation [N_tot, P^dag_i P_j] = 0.
"""
function verify_five_graded_transfer_identity(; m_modes::Int=3)
    n_tot = 2 * m_modes
    car = build_jordan_wigner_car(n_tot)
    Id = Matrix{Float64}(I, car.dim, car.dim)

    max_car_err = 0.0
    for p in 1:n_tot, q in 1:n_tot
        e_aa = norm(car.a[p] * car.a[q] .+ car.a[q] * car.a[p])
        e_ad = norm(car.a[p] * car.adag[q] .+ car.adag[q] * car.a[p] .- (p == q ? Id : zeros(car.dim, car.dim)))
        max_car_err = max(max_car_err, e_aa, e_ad)
    end

    N_tot = sum(car.adag[p] * car.a[p] for p in 1:n_tot)

    # Index convention: mode (i, +) -> i, mode (i, -) -> m_modes + i
    pairDag(i) = car.adag[i] * car.adag[m_modes + i]
    pairAnn(j) = car.a[m_modes + j] * car.a[j]

    max_chain_err = 0.0
    max_num_err = 0.0
    for i in 1:m_modes, j in 1:m_modes
        lhs = (car.adag[i] * car.a[j]) * (car.adag[m_modes + i] * car.a[m_modes + j])
        rhs = pairDag(i) * pairAnn(j)
        max_chain_err = max(max_chain_err, norm(lhs .- rhs))
        max_num_err = max(max_num_err, norm(N_tot * lhs .- lhs * N_tot))
    end

    # ChP (chiral-parity / chiplex) selection rule check directly in the 2^(2m) Fock space:
    # Build the exact Z2 fermion-parity involution Chi = prod_{i=1}^m (I - 2 a^dag_{i,-} a_{i,-})
    # (Chi^2 = I) and the number-conserving chiplex-odd inter-species transition operator
    # T_chp = a^dag_{1,-} a_{1,+} + a^dag_{1,+} a_{1,-} (Chi * T_chp = -T_chp * Chi).
    Chi = copy(Id)
    for i in 1:m_modes
        n_minus_i = car.adag[m_modes + i] * car.a[m_modes + i]
        Chi = Chi * (Id .- 2.0 .* n_minus_i)
    end
    T_chp = car.adag[m_modes + 1] * car.a[1] .+ car.adag[1] * car.a[m_modes + 1]
    max_car_err = max(max_car_err, norm(Chi * Chi .- Id), norm(Chi * T_chp .+ T_chp * Chi),
                      norm(N_tot * T_chp .- T_chp * N_tot))

    vac = zeros(Float64, car.dim); vac[1] = 1.0
    psi_p = car.adag[1] * vac            # Chi |psi_p> = +|psi_p> (even (-) parity)
    psi_m = car.adag[m_modes + 1] * vac  # Chi |psi_m> = -|psi_m> (odd  (-) parity)
    same_err = abs(dot(psi_p, T_chp * psi_p)) + abs(dot(psi_m, T_chp * psi_m))
    opp_nz = abs(dot(psi_m, T_chp * psi_p)) > 0.5

    return TransferVerificationResult(
        m_modes, car.dim,
        max_car_err, max_chain_err, max_num_err,
        same_err, opp_nz,
    )
end

"""
    compare_with_ensdf_benchmarks(s2_result, s3_result) -> Vector{BenchmarkComparisonRow}

Aligns Band 1 (yrast) and Band 2 (yrare) energies relative to the 9+ bandhead
(440.1 keV in ENSDF relative to 8- isomer), and tabulates Stage 2 PRM, Stage 3 AMP+GCM,
and ENSDF / Starosta / Tonev experimental values across I = 9..20.
"""
function compare_with_ensdf_benchmarks(s2_result, s3_result)::Vector{BenchmarkComparisonRow}
    rows = BenchmarkComparisonRow[]
    obs2 = Dict(o.spin => o for o in s2_result.observables)
    e9_prm = obs2[9].E1_MeV
    e9_exp = 0.4401

    for bm in ENSDF_PR134_BENCHMARKS
        I = bm.spin
        o2 = obs2[I]
        st3 = s3_result.spin_states[I]
        E1_rel = (o2.E1_MeV - e9_prm) + e9_exp
        E2_rel = (o2.E2_MeV - e9_prm) + e9_exp
        push!(rows, BenchmarkComparisonRow(
            I,
            E1_rel,
            E2_rel,
            o2.dE_keV,
            st3.dE_keV,
            bm.dE_exp_keV,
            o2.BM1_over_BE2_band1,
            o2.BM1_over_BE2_band2,
            st3.BM1_over_BE2_band1,
            bm.BM1_over_BE2_band1_exp,
            o2.BE2_band1_over_band2,
            st3.BE2_band1_over_band2,
        ))
    end
    return rows
end

"""
    run_stage5_certification(s1_result, s2_result, s3_result, s4_result) -> Stage5Result

Executes Stage 5 transfer identity checks, ENSDF/Starosta/Tonev comparisons,
odd-even staggering and Band 1 vs. Band 2 B(E2) comparison, and produces the
structured CPC certification summary.
"""
function run_stage5_certification(s1_result, s2_result, s3_result, s4_result)::Stage5Result
    t0 = time()
    tr_verif = verify_five_graded_transfer_identity(; m_modes=3)
    table = compare_with_ensdf_benchmarks(s2_result, s3_result)

    cw_rows = filter(r -> 13 <= r.spin <= 16, table)
    max_dE_prm = maximum(r.dE_prm_keV for r in cw_rows)
    max_dE_gcm = maximum(r.dE_gcm_keV for r in cw_rows)
    min_abs_exp = minimum(abs(r.dE_exp_keV) for r in cw_rows)

    obs2 = Dict(o.spin => o for o in s2_result.observables)
    dS17_18 = obs2[18].S1_MeV_per_hbar - obs2[17].S1_MeV_per_hbar
    dS18_19 = obs2[19].S1_MeV_per_hbar - obs2[18].S1_MeV_per_hbar
    dS19_20 = obs2[20].S1_MeV_per_hbar - obs2[19].S1_MeV_per_hbar
    stag_ok = (dS17_18 * dS18_19 < 0.0) && (dS18_19 * dS19_20 < 0.0)

    mean_b12_prm = sum(r.BE2_1_over_2_prm for r in cw_rows) / length(cw_rows)
    mean_b12_gcm = sum(r.BE2_1_over_2_gcm for r in cw_rows) / length(cw_rows)
    be2_gt = any(r.BE2_1_over_2_prm >= 1.0 for r in cw_rows)

    summary_lines = String[
        "Stage 1 (Microscopic RHB + Krein Cayley + Dual-FAM): beta2=$(round(s1_result.beta2_min, digits=3)), gamma=$(round(s1_result.gamma_deg_min, digits=1)) deg, Delta_p=$(round(s1_result.Delta_p_MeV, digits=3)) MeV, Delta_n=$(round(s1_result.Delta_n_MeV, digits=3)) MeV, J=(J_s=$(round(s1_result.J_s, digits=2)), J_i=$(round(s1_result.J_i, digits=2)), J_l=$(round(s1_result.J_l, digits=2))) hbar^2/MeV",
        "Stage 2 (Pure Real-Symmetric 2-qp PRM): max_imag=$(s2_result.max_imag_entry), max_d2_err=$(@sprintf("%.2e", s2_result.max_d2_err)), dE(13..16)=[$(@sprintf("%.2f", s2_result.min_dE_chiral_window_keV)), $(@sprintf("%.2f", max_dE_prm))] keV",
        "Stage 3 (Factor-Free 3D AMP+GCM + Ozaki-II + Drazin): max ||WNW - P_kept||_F=$(@sprintf("%.2e", s3_result.max_whitening_err_frob)), max_drazin_err=$(@sprintf("%.2e", s3_result.max_drazin_err)), dE_GCM(13..16)<=$(@sprintf("%.2f", max_dE_gcm)) keV",
        "Stage 4 (Majorana Stars + QGT Berry Phase): min chi_Maj2(13..16)=$(@sprintf("%.4f", s4_result.min_chi_maj2_chiral_window)), coplanar chi_Maj2=$(@sprintf("%.2e", s4_result.coplanar_chi_maj2)), perm_err=$(@sprintf("%.2e", s4_result.max_perm_invariance_err)), gamma_Berry=$(@sprintf("%.6f", s4_result.qgt_berry.gamma_berry_rad)) rad (|gamma-pi|=$(@sprintf("%.2e", s4_result.qgt_berry.berry_pi_err)))",
        "Stage 5 (Transfer + ENSDF/Starosta/Tonev): CAR chain residual=$(@sprintf("%.2e", tr_verif.max_single_pair_chain_err)), ENSDF min |dE_exp(15+)|=$(min_abs_exp) keV, Tonev cw mean B(E2)_1/B(E2)_2=$(@sprintf("%.3f", mean_b12_prm)) (PRM) / $(@sprintf("%.3f", mean_b12_gcm)) (GCM)",
    ]

    return Stage5Result(
        tr_verif,
        table,
        max_dE_prm,
        max_dE_gcm,
        min_abs_exp,
        stag_ok,
        be2_gt,
        mean_b12_prm,
        mean_b12_gcm,
        summary_lines,
        time() - t0,
    )
end

end # module CoreClusterPatchENSDFGB10

# run_pr134_end_to_end.jl
# End-to-end 5-stage 134Pr (Z=59, N=75, A=134) Nuclear 3D Chirality simulation runner.
# Writes:
#   - artifacts/pr134_chirality/pr134_full_analysis_report.txt
#   - artifacts/pr134_chirality/pr134_full_analysis_summary.json

using Dates
using LinearAlgebra
using Printf

const SCRIPT_DIR = @__DIR__
const REPO_ROOT = normpath(joinpath(SCRIPT_DIR, "..", ".."))
const ARTIFACT_DIR = joinpath(REPO_ROOT, "artifacts", "pr134_chirality")

include(joinpath(SCRIPT_DIR, "krein_real_tensor_bridge.jl"))
include(joinpath(SCRIPT_DIR, "ge64_hfb_grassmann.jl"))
include(joinpath(SCRIPT_DIR, "ge64_metriplectic_hfb.jl"))
include(joinpath(SCRIPT_DIR, "dirac_walecka_selfconsistent_rhb.jl"))
include(joinpath(SCRIPT_DIR, "solve_triaxial_prm_2p.jl"))
include(joinpath(SCRIPT_DIR, "ozaki2_drazin_pinv.jl"))
include(joinpath(SCRIPT_DIR, "gb10_gcm_whitening_invsqrt_ozaki2.jl"))
include(joinpath(SCRIPT_DIR, "MajoranaQGTDiagnostics.jl"))
include(joinpath(SCRIPT_DIR, "core_cluster_patch_ensdf_gb10.jl"))

using .KreinRealTensorBridge
using .Ge64HFBGrassmann
using .Ge64MetriplecticHFB
using .DiracWaleckaSelfConsistentRHB
using .TriaxialPRM2P
using .Ozaki2DrazinPinv
using .GB10GCMWhiteningOzaki2
using .MajoranaQGTDiagnostics
using .CoreClusterPatchENSDFGB10

function _json_val(v)
    if v isa AbstractString
        escaped = replace(v, "\\" => "\\\\", "\"" => "\\\"", "\n" => "\\n")
        return "\"" * escaped * "\""
    elseif v isa Bool
        return v ? "true" : "false"
    elseif v isa Integer
        return string(v)
    elseif v isa AbstractFloat
        if isnan(v) || isinf(v)
            return "null"
        end
        return @sprintf("%.16g", v)
    elseif v isa AbstractVector
        return "[" * join((_json_val(x) for x in v), ", ") * "]"
    elseif v isa NamedTuple || v isa Dict
        pairs_iter = v isa Dict ? sort(collect(pairs(v)); by=p -> string(first(p))) : pairs(v)
        parts = String[]
        for (k, val) in pairs_iter
            push!(parts, _json_val(string(k)) * ": " * _json_val(val))
        end
        return "{\n  " * join(parts, ",\n  ") * "\n}"
    else
        return _json_val(string(v))
    end
end

function run_end_to_end()
    t_total_0 = time()
    mkpath(ARTIFACT_DIR)

    println("====================================================================")
    println("  134Pr (Z=59, N=75, A=134) 5-Stage Nuclear 3D Chirality Pipeline")
    println("====================================================================")

    # Stage 1: Microscopic NL3 RHB + Krein-Majorana Cayley cooling + Dual-FAM TVI
    println("\n[Stage 1] Running microscopic NL3 Dirac-Walecka + Nilsson RHB & Dual-FAM...")
    s1 = run_stage1_pr134()
    @printf("  PES minimum: beta2 = %.4f, gamma = %.2f deg, E_min = %.4f MeV\n",
            s1.beta2_min, s1.gamma_deg_min, s1.E_min_MeV)
    @printf("  Pairing gaps: Delta_p = %.4f MeV, Delta_n = %.4f MeV\n",
            s1.Delta_p_MeV, s1.Delta_n_MeV)
    @printf("  Dual-FAM TVI: J_s = %.3f, J_i = %.3f, J_l = %.3f hbar^2/MeV\n",
            s1.J_s, s1.J_i, s1.J_l)
    @printf("  Cayley residuals: idem = %.2e, sym = %.2e, ph = %.2e, orth = %.2e\n",
            s1.cayley_idem_err, s1.cayley_sym_err, s1.cayley_ph_err, s1.cayley_orth_err)
    @printf("  Runtime: %.3f s\n", s1.runtime_sec)

    # Stage 2: Pure Real-Symmetric 2-qp Triaxial PRM (I = 9..22)
    println("\n[Stage 2] Running pure real-symmetric 2-qp pi h11/2 x nu h11/2^-1 PRM...")
    s2 = solve_triaxial_prm_134pr(;
        beta2 = s1.beta2_min,
        gamma_deg = s1.gamma_deg_min,
        J_s = s1.J_s,
        J_i = s1.J_i,
        J_l = s1.J_l,
        Delta_p = s1.Delta_p_MeV,
        Delta_n = s1.Delta_n_MeV,
        spins = 9:22,
        include_vpn = true,
    )
    @printf("  Chiral window (I=13..16) dE: [%.2f, %.2f] keV (max_imag = %.1f, max_d2_err = %.2e)\n",
            s2.min_dE_chiral_window_keV, s2.max_dE_chiral_window_keV,
            s2.max_imag_entry, s2.max_d2_err)
    @printf("  Runtime: %.3f s\n", s2.runtime_sec)

    # Stage 3: Factor-Free 3D TAC + Robledo Pfaffian 3D AMP+GCM + Ozaki-II + Drazin
    println("\n[Stage 3] Running factor-free 3D AMP+GCM (Newton-Schulz + Ozaki-II + Drazin)...")
    s3 = run_stage3_amp_gcm_134pr(;
        beta2 = s1.beta2_min,
        gamma_deg = s1.gamma_deg_min,
        J_s = s1.J_s,
        J_i = s1.J_i,
        J_l = s1.J_l,
        Delta_p = s1.Delta_p_MeV,
        Delta_n = s1.Delta_n_MeV,
        spins = 9:20,
    )
    @printf("  Robledo 3D kernel: rank = %d/%d, ||WNW - P_kept||_F = %.2e\n",
            s3.robledo_pfaffian_whitening.rank_kept,
            size(s3.robledo_pfaffian_whitening.P_kept, 1),
            s3.robledo_pfaffian_whitening.whitening_err_frob)
    @printf("  Max whitening residual (all I=9..20 + Robledo): %.2e (target <= 1e-15)\n",
            s3.max_whitening_err_frob)
    @printf("  Max Drazin splitting residual: %.2e\n", s3.max_drazin_err)
    @printf("  Runtime: %.3f s\n", s3.runtime_sec)

    # Stage 4: Majorana Star Geometry & QGT Berry Phase
    println("\n[Stage 4] Running Majorana spin-coherent stars & QGT Berry phase diagnostics...")
    s4 = run_stage4_diagnostics(s3, s2)
    @printf("  Chiral window min chi_Maj2(I=13..16): %.4f (coplanar test: %.2e)\n",
            s4.min_chi_maj2_chiral_window, s4.coplanar_chi_maj2)
    @printf("  S_{2I} permutation invariance max err: %.2e, Vieta err: %.2e\n",
            s4.max_perm_invariance_err, s4.max_vieta_err)
    @printf("  QGT Berry curvature Omega_{beta,gamma}: %.4e\n", s4.qgt_berry.Omega_beta_gamma)
    @printf("  Closed-loop Berry phase (encircling): %.6f rad (|gamma - pi| = %.2e); contractible: %.2e rad\n",
            s4.qgt_berry.gamma_berry_rad, s4.qgt_berry.berry_pi_err, s4.qgt_berry.contractible_zero_err)
    @printf("  Runtime: %.3f s\n", s4.runtime_sec)

    # Stage 5: Transfer Observables & ENSDF/Starosta/Tonev Benchmarks
    println("\n[Stage 5] Running 5-graded transfer CAR checks & ENSDF/Tonev/Starosta comparison...")
    s5 = run_stage5_certification(s1, s2, s3, s4)
    @printf("  CAR chain == pair transfer err: %.2e (Fock dim %d, modes %d)\n",
            s5.transfer_verif.max_single_pair_chain_err,
            s5.transfer_verif.fock_dim,
            2 * s5.transfer_verif.n_modes_per_species)
    @printf("  Tonev B(E2)_1 / B(E2)_2 cw mean: %.3f (PRM), %.3f (GCM)\n",
            s5.mean_be2_ratio_cw_prm, s5.mean_be2_ratio_cw_gcm)
    @printf("  Runtime: %.3f s\n", s5.runtime_sec)

    total_time = time() - t_total_0

    # Write detailed text report
    report_path = joinpath(ARTIFACT_DIR, "pr134_full_analysis_report.txt")
    open(report_path, "w") do io
        println(io, "================================================================================")
        println(io, "  134Pr (Z=59, N=75, A=134) End-to-End 5-Stage Nuclear Chirality Report")
        println(io, "  Generated: ", Dates.format(now(), "yyyy-mm-dd HH:MM:SS"))
        println(io, "================================================================================\n")

        println(io, "STAGE 1 — Microscopic NL3 RHB + Krein-Majorana Cayley Cooling + Dual-FAM TVI")
        println(io, "  N_sh = 12, orbitals/species = $(s1.n_orbitals_per_species), active N_qp = $(s1.n_qp_active)")
        @printf(io, "  NL3 saturation m*/m_N = %.4f, S(0) = %.2f MeV, V_omega(0) = %.2f MeV\n",
                s1.nl3_m_star_ratio, s1.nl3_S0_MeV, s1.nl3_Vomega0_MeV)
        @printf(io, "  Triaxial PES minimum: beta2 = %.4f, gamma = %.2f deg, E_min = %.4f MeV\n",
                s1.beta2_min, s1.gamma_deg_min, s1.E_min_MeV)
        @printf(io, "  Pairing gaps: Delta_p = %.4f MeV, Delta_n = %.4f MeV\n",
                s1.Delta_p_MeV, s1.Delta_n_MeV)
        @printf(io, "  Dual-FAM TVI: J_s = %.3f, J_i = %.3f, J_l = %.3f hbar^2/MeV (J_i > J_s, J_l: %s)\n",
                s1.J_s, s1.J_i, s1.J_l, string(s1.J_i > s1.J_s && s1.J_i > s1.J_l))
        @printf(io, "  Cayley cooling residuals: idem=%.2e, sym=%.2e, ph=%.2e, orth=%.2e, dE_cool=%.4f\n\n",
                s1.cayley_idem_err, s1.cayley_sym_err, s1.cayley_ph_err, s1.cayley_orth_err, s1.cayley_energy_drop)

        println(io, "STAGE 2 & STAGE 3 — 2-qp Triaxial PRM & Factor-Free 3D AMP+GCM Observables (I = 9..20)")
        @printf(io, "  PRM max_imag = %.1f, max_d2_err = %.2e, chi_pn = %.5f MeV fm^-4\n",
                s2.max_imag_entry, s2.max_d2_err, s2.chi_pn_MeV_fm4)
        @printf(io, "  Stage 3 max ||WNW - P_kept||_F = %.2e, max Drazin err = %.2e\n",
                s3.max_whitening_err_frob, s3.max_drazin_err)
        @printf(io, "  %-4s  %-8s  %-8s  %-8s  %-8s  %-8s  %-9s  %-9s  %-9s  %-8s\n",
                "Spin", "dE_PRM", "dE_GCM", "dE_EXP", "BM1/BE2_1", "BM1/BE2_2", "BM1/BE2_G", "BM1/BE2_E", "BE2_1/2_P", "chi_Maj2")
        for r in s5.comparison_table
            chi2_val = s4.star_analyses_stage3[r.spin].chi_maj2
            exp_de_s = isnan(r.dE_exp_keV) ? "   ---  " : @sprintf("%8.1f", r.dE_exp_keV)
            exp_r_s  = isnan(r.BM1_BE2_exp_1) ? "   ---   " : @sprintf("%9.2f", r.BM1_BE2_exp_1)
            @printf(io, "  %3d+  %8.2f  %8.2f  %s  %9.2f  %9.2f  %9.2f  %s  %9.3f  %8.4f\n",
                    r.spin, r.dE_prm_keV, r.dE_gcm_keV, exp_de_s,
                    r.BM1_BE2_prm_1, r.BM1_BE2_prm_2, r.BM1_BE2_gcm_1, exp_r_s,
                    r.BE2_1_over_2_prm, chi2_val)
        end
        println(io)

        println(io, "STAGE 4 — Majorana Spin-Coherent Stars & QGT Berry Phase")
        @printf(io, "  Min chi_Maj2(13..16) = %.4f, Coplanar chi_Maj2 = %.2e\n",
                s4.min_chi_maj2_chiral_window, s4.coplanar_chi_maj2)
        @printf(io, "  Max S_{2I} permutation invariance err = %.2e, Vieta err = %.2e\n",
                s4.max_perm_invariance_err, s4.max_vieta_err)
        @printf(io, "  QGT metric = [[%.4f, %.4f], [%.4f, %.4f]], Omega_{beta,gamma} = %.4e\n",
                s4.qgt_berry.Q_metric[1, 1], s4.qgt_berry.Q_metric[1, 2],
                s4.qgt_berry.Q_metric[2, 1], s4.qgt_berry.Q_metric[2, 2],
                s4.qgt_berry.Omega_beta_gamma)
        @printf(io, "  Closed-loop Berry phase (N=%d) = %.6f rad, |gamma - pi| = %.2e\n\n",
                s4.qgt_berry.n_loop_steps, s4.qgt_berry.gamma_berry_rad, s4.qgt_berry.berry_pi_err)

        println(io, "STAGE 5 — Chiral Transfer CAR Identity, Benchmarks & CPC Summary")
        @printf(io, "  CAR anticomm err = %.2e, Single/Pair chain err = %.2e, Number comm err = %.2e\n",
                s5.transfer_verif.max_car_anticomm_err,
                s5.transfer_verif.max_single_pair_chain_err,
                s5.transfer_verif.max_number_comm_err)
        for line in s5.cpc_summary_lines
            println(io, "  * ", line)
        end
        @printf(io, "\nTotal end-to-end runtime: %.3f s\n", total_time)
    end

    # Write structured JSON summary
    json_path = joinpath(ARTIFACT_DIR, "pr134_full_analysis_summary.json")
    summary_obj = (
        nucleus = "134Pr",
        Z = 59,
        N = 75,
        A = 134,
        timestamp = Dates.format(now(), "yyyy-mm-ddTHH:MM:SS"),
        total_runtime_sec = total_time,
        stage1 = (
            beta2_min = s1.beta2_min,
            gamma_deg_min = s1.gamma_deg_min,
            E_min_MeV = s1.E_min_MeV,
            Delta_p_MeV = s1.Delta_p_MeV,
            Delta_n_MeV = s1.Delta_n_MeV,
            J_s = s1.J_s,
            J_i = s1.J_i,
            J_l = s1.J_l,
            nl3_m_star_ratio = s1.nl3_m_star_ratio,
            n_orbitals_per_species = s1.n_orbitals_per_species,
            n_qp_active = s1.n_qp_active,
            cayley_idem_err = s1.cayley_idem_err,
            cayley_sym_err = s1.cayley_sym_err,
            cayley_ph_err = s1.cayley_ph_err,
            cayley_orth_err = s1.cayley_orth_err,
            runtime_sec = s1.runtime_sec,
        ),
        stage2 = (
            max_imag_entry = s2.max_imag_entry,
            max_d2_err = s2.max_d2_err,
            min_dE_chiral_window_keV = s2.min_dE_chiral_window_keV,
            max_dE_chiral_window_keV = s2.max_dE_chiral_window_keV,
            kappa_p_MeV = s2.kappa_p_MeV,
            kappa_n_MeV = s2.kappa_n_MeV,
            chi_pn_MeV_fm4 = s2.chi_pn_MeV_fm4,
            g_R = s2.g_R,
            Q0_eb = s2.Q0_eb,
            runtime_sec = s2.runtime_sec,
        ),
        stage3 = (
            n_tac_configs = s3.n_tac_configs,
            robledo_rank_kept = s3.robledo_pfaffian_whitening.rank_kept,
            robledo_n_singular = s3.robledo_pfaffian_whitening.n_kato_bruhat_singular,
            robledo_whitening_err_frob = s3.robledo_pfaffian_whitening.whitening_err_frob,
            max_whitening_err_frob = s3.max_whitening_err_frob,
            max_drazin_err = s3.max_drazin_err,
            max_dE_chiral_window_keV = s3.max_dE_chiral_window_keV,
            runtime_sec = s3.runtime_sec,
        ),
        stage4 = (
            min_chi_maj2_chiral_window = s4.min_chi_maj2_chiral_window,
            coplanar_chi_maj2 = s4.coplanar_chi_maj2,
            max_perm_invariance_err = s4.max_perm_invariance_err,
            max_vieta_err = s4.max_vieta_err,
            Omega_beta_gamma = s4.qgt_berry.Omega_beta_gamma,
            gamma_berry_rad = s4.qgt_berry.gamma_berry_rad,
            berry_pi_err = s4.qgt_berry.berry_pi_err,
            chi_maj2_by_spin = [(spin = I, chi_maj2 = s4.star_analyses_stage3[I].chi_maj2, chi_maj_rms = s4.star_analyses_stage3[I].chi_maj_rms) for I in 9:20],
            runtime_sec = s4.runtime_sec,
        ),
        stage5 = (
            car_anticomm_err = s5.transfer_verif.max_car_anticomm_err,
            single_pair_chain_err = s5.transfer_verif.max_single_pair_chain_err,
            number_comm_err = s5.transfer_verif.max_number_comm_err,
            chp_same_sector_err = s5.transfer_verif.chp_same_sector_vanishing_err,
            chiral_window_max_dE_prm_keV = s5.chiral_window_max_dE_prm_keV,
            chiral_window_max_dE_gcm_keV = s5.chiral_window_max_dE_gcm_keV,
            bm1_be2_staggering_alternates = s5.bm1_be2_staggering_alternates,
            mean_be2_ratio_cw_prm = s5.mean_be2_ratio_cw_prm,
            mean_be2_ratio_cw_gcm = s5.mean_be2_ratio_cw_gcm,
            spin_table = s5.comparison_table,
            runtime_sec = s5.runtime_sec,
        ),
    )
    open(json_path, "w") do io
        println(io, _json_val(summary_obj))
    end

    println("\nWrote report : ", report_path)
    println("Wrote summary: ", json_path)
    @printf("Total runtime: %.3f s\n", total_time)
    return (s1=s1, s2=s2, s3=s3, s4=s4, s5=s5, report_path=report_path, json_path=json_path)
end

if abspath(PROGRAM_FILE) == @__FILE__
    run_end_to_end()
end

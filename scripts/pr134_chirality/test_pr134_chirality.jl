# test_pr134_chirality.jl
# Black-box acceptance and regression test suite for 134Pr 5-Stage Nuclear Chirality.
# Covers Stages 1-5:
#   Stage 1: Krein-Majorana packing, Grassmann/Pfaffian, Cayley metriplectic cooling,
#            134Pr NL3 RHB triaxial PES minimum & Dual-FAM TVI
#   Stage 2: Pure real-symmetric 2-qp PRM (dim 36(2I+1)), chiral doublet splitting,
#            B(M1)/B(E2), odd-even staggering, Tonev Band 1 vs Band 2 B(E2)
#   Stage 3: SVD-free AST/source audit, Ozaki-II CRT GEMM vs BigFloat, Drazin inverse
#            regularization, 3D TAC + Robledo Pfaffian 3D AMP+GCM + Newton-Schulz whitening
#   Stage 4: Majorana stars & Vieta, S_{2I}-invariant chi_Maj2, coplanar=0,
#            QGT Berry curvature & closed-loop Berry phase == pi (mod 2pi)
#   Stage 5: 5-graded CAR single-vs-pair transfer identity, ENSDF/Starosta/Tonev
#            benchmarks, and E2E artifact generation checks

using Test
using LinearAlgebra
using Random

include(joinpath(@__DIR__, "krein_real_tensor_bridge.jl"))
include(joinpath(@__DIR__, "ge64_hfb_grassmann.jl"))
include(joinpath(@__DIR__, "ge64_metriplectic_hfb.jl"))
include(joinpath(@__DIR__, "dirac_walecka_selfconsistent_rhb.jl"))
include(joinpath(@__DIR__, "solve_triaxial_prm_2p.jl"))
include(joinpath(@__DIR__, "ozaki2_drazin_pinv.jl"))
include(joinpath(@__DIR__, "gb10_gcm_whitening_invsqrt_ozaki2.jl"))
include(joinpath(@__DIR__, "MajoranaQGTDiagnostics.jl"))
include(joinpath(@__DIR__, "core_cluster_patch_ensdf_gb10.jl"))

using .KreinRealTensorBridge
using .Ge64HFBGrassmann
using .Ge64MetriplecticHFB
using .DiracWaleckaSelfConsistentRHB
using .TriaxialPRM2P
using .Ozaki2DrazinPinv
using .GB10GCMWhiteningOzaki2
using .MajoranaQGTDiagnostics
using .CoreClusterPatchENSDFGB10

module PR134E2ERunner
    include(joinpath(@__DIR__, "run_pr134_end_to_end.jl"))
end

function _ast_banned_svd_symbols(expr)::Vector{String}
    banned = Set([:svd, :svdvals, :svdfact, :dgesdd, :gesdd, :dgesvd, :gesvd])
    found = String[]
    function walk(node)
        if node isa Symbol
            (node in banned || occursin("gesdd", lowercase(String(node)))) && push!(found, String(node))
        elseif node isa Expr
            if node.head == :call && !isempty(node.args)
                fn = node.args[1]
                if fn == :opnorm || (fn isa Expr && fn.head == :. && length(fn.args) >= 2 && fn.args[2] == QuoteNode(:opnorm))
                    # opnorm(X) defaults to p=2 (SVD spectral norm), and opnorm(X, 2) calls svdvals!
                    if length(node.args) == 2 || (length(node.args) >= 3 && node.args[3] == 2)
                        push!(found, "opnorm(..., 2)")
                    end
                end
            end
            for arg in node.args
                walk(arg)
            end
        end
    end
    walk(expr)
    return found
end

@testset "134Pr 5-Stage Nuclear Chirality — Full Suite (Stages 1-5)" begin

    @testset "Stage 1A: Krein-Majorana Real Embedding & HFB Duality" begin
        rng = MersenneTwister(13401)
        m = 6
        X = randn(rng, m, m) .+ 1im .* randn(rng, m, m)
        Y = randn(rng, m, m) .+ 1im .* randn(rng, m, m)

        PhiX = krein_pack(X)
        PhiY = krein_pack(Y)
        @test eltype(PhiX) == Float64
        @test size(PhiX) == (2m, 2m)
        @test norm(PhiX * PhiY .- krein_pack(X * Y)) <= 1e-13
        @test norm(transpose(PhiX) .- krein_pack(adjoint(X))) <= 1e-13
        @test norm(krein_unpack(PhiX) .- X) <= 1e-14

        N = 4
        J_R = krein_complex_structure(2N)
        C_R = krein_ph_involution_real(N)
        I4N = Matrix{Float64}(I, 4N, 4N)
        @test norm(J_R * J_R .+ I4N) <= 1e-14
        @test norm(J_R .+ transpose(J_R)) <= 1e-14
        @test norm(C_R * C_R .- I4N) <= 1e-14
        @test norm(C_R * J_R .+ J_R * C_R) <= 1e-14

        # Valid skew-symmetric Thouless Z -> exact Hermitian idempotent HFB density
        Z_raw = randn(rng, N, N) .+ 1im .* randn(rng, N, N)
        Z = 0.5 .* (Z_raw .- transpose(Z_raw))
        rho, kappa = hfb_densities_from_thouless(Z)
        R_C = hfb_density_complex(rho, kappa)

        h0 = randn(rng, N, N) .+ 1im .* randn(rng, N, N)
        h = 0.5 .* (h0 .+ adjoint(h0))
        d0 = randn(rng, N, N) .+ 1im .* randn(rng, N, N)
        delta = 0.5 .* (d0 .- transpose(d0))
        H_C = hfb_hamiltonian_complex(h, delta, 0.25)

        R_km = krein_pack(R_C)
        H_km = krein_pack(H_C)
        res = verify_krein_residuals(R_km, H_km)
        @test res.symmetry_err <= 1e-13
        @test res.idempotency_err <= 1e-13
        @test res.ph_density_err <= 1e-13
        @test res.ph_ham_err <= 1e-13
        @test res.commute_JR_R_err <= 1e-13
        @test res.commute_JR_H_err <= 1e-13
        @test res.km_structure_err <= 1e-13
    end

    @testset "Stage 1B: Grassmannian Cayley Retraction & Robledo Pfaffian" begin
        rng = MersenneTwister(13402)
        n = 8
        A = randn(rng, n, n)
        Om = 0.25 .* (A .- transpose(A))
        U = cayley_orthogonal(Om)
        @test norm(transpose(U) * U - I) <= 1e-14
        @test abs(det(U) - 1.0) <= 1e-13

        # Pfaffian^2 == det for even dimension, 0 for odd dimension
        K_raw = randn(rng, 6, 6) .+ 1im .* randn(rng, 6, 6)
        K_skew = K_raw .- transpose(K_raw)
        pf = parlett_reid_pfaffian(K_skew)
        @test abs(pf^2 - det(K_skew)) <= 1e-10 * max(1.0, abs(det(K_skew)))
        K_odd = randn(rng, 5, 5)
        @test parlett_reid_pfaffian(K_odd .- transpose(K_odd)) == 0.0

        # Normalized Robledo Bogoliubov overlap: <Phi | Phi> = 1 and Cauchy-Schwarz <= 1
        M = 4
        Z1r = randn(rng, M, M) .+ 1im .* randn(rng, M, M); Z1 = 0.3 .* (Z1r .- transpose(Z1r))
        Z2r = randn(rng, M, M) .+ 1im .* randn(rng, M, M); Z2 = 0.3 .* (Z2r .- transpose(Z2r))
        ov11 = robledo_thouless_overlap(Z1, Z1)
        ov22 = robledo_thouless_overlap(Z2, Z2)
        ov12 = robledo_thouless_overlap(Z1, Z2)
        @test real(ov11) > 0.0
        @test real(ov22) > 0.0
        @test abs(ov12) / sqrt(real(ov11) * real(ov22)) <= 1.0 + 1e-13

        # Cross-check Robledo overlap for canonical 2-mode BCS state:
        # |Phi(z)> = (u + v a_1^+ a_2^+)|0>, z = v/u => <Phi(z1)|Phi(z2)>_raw = 1 + conj(z1)*z2
        z1 = 0.4 + 0.2im
        z2 = -0.3 + 0.5im
        Z_bcs1 = [0.0 z1; -z1 0.0]
        Z_bcs2 = [0.0 z2; -z2 0.0]
        @test abs(robledo_thouless_overlap(Z_bcs1, Z_bcs2) - (1.0 + conj(z1) * z2)) <= 1e-13

        # Bogoliubov (U, V) overlap normalization
        u1 = 1 / sqrt(1 + abs2(z1)); v1 = z1 * u1
        u2 = 1 / sqrt(1 + abs2(z2)); v2 = z2 * u2
        Ub1 = Diagonal([u1, u1]); Vb1 = [0.0 v1; -v1 0.0]
        Ub2 = Diagonal([u2, u2]); Vb2 = [0.0 v2; -v2 0.0]
        @test abs(robledo_bogoliubov_overlap(Ub1, Vb1, Ub1, Vb1) - 1.0) <= 1e-13
        expected_bcs_ov = (conj(u1) * u2 + conj(v1) * v2)
        @test abs(abs(robledo_bogoliubov_overlap(Ub1, Vb1, Ub2, Vb2)) - abs(expected_bcs_ov)) <= 1e-13
    end

    @testset "Stage 1C: Symmetry-Adapted Cayley Metriplectic Cooling" begin
        N = 6
        J_R = krein_complex_structure(2N)
        # Kramers-paired single-particle levels with parity & D2 grading
        e_p = [-2.0, -0.8, 0.9]
        p_p = [1.0, -1.0, 1.0]
        e_full = repeat(e_p, inner=2)
        p_full = repeat(p_p, inner=2)
        d2_full = repeat([1.0, -1.0, 1.0], inner=2)

        S_pair = zeros(ComplexF64, N, N)
        for k in 1:3
            S_pair[2k - 1, 2k] = 1.0
            S_pair[2k, 2k - 1] = -1.0
        end
        H_C = hfb_hamiltonian_complex(Matrix{ComplexF64}(Diagonal(e_full)), 0.9 .* S_pair, 0.0)
        H_km = 0.5 .* (krein_pack(H_C) .+ transpose(krein_pack(H_C)))
        Pi_P = pack_symmetry_nambu(Matrix{ComplexF64}(Diagonal(p_full)))
        Pi_D2 = pack_symmetry_nambu(Matrix{ComplexF64}(Diagonal(d2_full)))
        sym_ops = [Pi_P, Pi_D2]

        R0 = initialize_krein_hfb_density(H_km, J_R; sym_ops=sym_ops, perturb_scale=0.35)
        Om = metriplectic_skew_generator(R0, H_km, -H_km, J_R; eta_H=0.02, eta_S=0.35)
        @test norm(Om .+ transpose(Om)) <= 1e-14

        step1 = metriplectic_cayley_step(R0, H_km, -H_km, J_R; eta_H=0.02, eta_S=0.35)
        @test step1.dS_diss > 0.0
        @test norm(transpose(step1.U) * step1.U - I) <= 1e-13

        res = cool_hfb_density(R0, _ -> H_km, J_R; n_steps=160, eta_H=0.02, eta_S=0.60, sym_ops=sym_ops, tol=1e-11)
        @test res.energies[end] < res.energies[1]
        @test all(diff(res.energies) .<= 1e-12)
        @test res.final_comm_err <= 1e-5
        @test res.final_comm_err <= 1e-5 * res.comm_residuals[1]
        @test res.final_idem_err <= 1e-12
        @test res.final_sym_err <= 1e-12
        @test res.max_orth_err <= 1e-12
    end

    @testset "Stage 1D: 134Pr NL3 RHB Triaxial PES, Gaps, Cayley Block & Dual-FAM TVI" begin
        nl3 = solve_nl3_radial_fields()
        @test 0.55 <= nl3.m_star_ratio <= 0.65
        @test nl3.S0_MeV < -250.0
        @test nl3.Vomega0_MeV > 200.0

        sec_e = build_parity_sector(1, 11)
        sec_o = build_parity_sector(-1, 11)
        @test length(sec_e.spatial) == 161
        @test length(sec_o.spatial) == 203
        @test 2 * (length(sec_e.spatial) + length(sec_o.spatial)) == 728

        s1 = run_stage1_pr134()
        @info "Stage 1 134Pr summary" beta2=s1.beta2_min gamma_deg=s1.gamma_deg_min Delta_p=s1.Delta_p_MeV Delta_n=s1.Delta_n_MeV J_s=s1.J_s J_i=s1.J_i J_l=s1.J_l n_qp=s1.n_qp_active runtime_s=s1.runtime_sec

        @test s1.n_orbitals_per_species == 728
        @test 900 <= s1.n_qp_active <= 1456
        @test 0.18 <= s1.beta2_min <= 0.22
        @test 25.0 <= s1.gamma_deg_min <= 30.0
        @test 0.90 <= s1.Delta_p_MeV <= 1.00
        @test 1.05 <= s1.Delta_n_MeV <= 1.15
        @test s1.Delta_p_MeV < s1.Delta_n_MeV
        @test s1.J_s > 0.0 && s1.J_i > 0.0 && s1.J_l > 0.0
        @test s1.J_i > s1.J_s && s1.J_i > s1.J_l
        @test s1.cayley_idem_err <= 1e-12
        @test s1.cayley_sym_err <= 1e-12
        @test s1.cayley_ph_err <= 1e-12
        @test s1.cayley_orth_err <= 1e-12
        @test s1.cayley_energy_drop > 0.0

        @testset "Stage 2: Pure Real-Symmetric 2-qp Triaxial PRM (pi h11/2 x nu h11/2^-1)" begin
            # Exact Clebsch-Gordan spot checks
            @test abs(clebsch_gordan_2(11, 11, 4, 0, 11, 11) - sqrt(55.0 / 91.0)) <= 1e-12
            @test clebsch_gordan_2(11, 11, 4, 0, 11, 9) == 0.0

            # Anomalous body-fixed rotor commutator vs normal particle commutator:
            # I_2 = -i Iy_im => [I_1, I_2] = -i I_3 <=> I_1*Iy_im - Iy_im*I_1 == +I_3
            # j_2 = -i jy_im => [j_1, j_2] = +i j_3 <=> j_1*jy_im - jy_im*j_1 == -j_3
            rop = rotor_operators(13)
            @test norm(rop.Ix .- transpose(rop.Ix)) <= 1e-14
            @test norm(rop.Iy_im .+ transpose(rop.Iy_im)) <= 1e-14
            @test norm((rop.Ix * rop.Iy_im .- rop.Iy_im * rop.Ix) .- rop.Iz) <= 1e-12

            jop = single_j_operators(5.5)
            @test norm(jop.jx .- transpose(jop.jx)) <= 1e-14
            @test norm(jop.jy_im .+ transpose(jop.jy_im)) <= 1e-14
            @test norm((jop.jx * jop.jy_im .- jop.jy_im * jop.jx) .+ jop.jz) <= 1e-12

            # Real-symmetric Coriolis sign flip: (Iy_im * Jy_im)^T == Iy_im * Jy_im
            C_y = kron(rop.Iy_im, jop.jy_im)
            @test norm(C_y .- transpose(C_y)) <= 1e-13

            # D2 projector dimension == 36*(2I+1) and orthonormality P^T P == I
            for spin in (9, 13, 16, 20)
                P = build_d2_projector(spin)
                @test size(P) == (144 * (2spin + 1), 36 * (2spin + 1))
                @test norm(Matrix(transpose(P) * P) - I) <= 1e-13
            end

            # End-to-end Stage 1 -> Stage 2 solve for I = 9..22 (explicitly passing Stage 1 gaps)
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
            # Non-trivial response of PRM eigenvalues & splittings to (Delta_p, Delta_n)
            s2_alt_gaps = solve_triaxial_prm_134pr(;
                beta2 = s1.beta2_min,
                gamma_deg = s1.gamma_deg_min,
                J_s = s1.J_s,
                J_i = s1.J_i,
                J_l = s1.J_l,
                Delta_p = 1.45,
                Delta_n = 1.60,
                spins = 14:15,
                include_vpn = true,
            )
            @test abs(s2_alt_gaps.spin_solutions[14].energies[1] - s2.spin_solutions[14].energies[1]) > 0.1
            @test abs(s2_alt_gaps.spin_solutions[14].dE_keV - s2.spin_solutions[14].dE_keV) > 1.0
            @info "Stage 2 134Pr PRM summary" max_dE_cw_keV=s2.max_dE_chiral_window_keV min_dE_cw_keV=s2.min_dE_chiral_window_keV max_d2_err=s2.max_d2_err runtime_s=s2.runtime_sec

            @test s2.max_imag_entry == 0.0
            @test s2.max_d2_err <= 1e-11
            @test s2.kappa_p_MeV > 0.0
            @test s2.kappa_n_MeV < 0.0
            @test s2.chi_pn_MeV_fm4 > 0.0
            @test abs(s2.g_R - 59.0 / 134.0) <= 1e-12
            @test s2.Q0_eb > 0.0

            for spin in 9:22
                sol = s2.spin_solutions[spin]
                @test eltype(sol.eigvecs_full) == Float64
                @test sol.dim_full == 144 * (2spin + 1)
                @test sol.dim_d2 == 36 * (2spin + 1)
                @test sol.symmetry_err <= 1e-12
                @test sol.d2_decoupling_err <= 1e-11
                @test sol.energies[2] >= sol.energies[1]
            end

            # Near-degenerate chiral doublet splitting <= 100 keV in I = 13..16
            for spin in 13:16
                @test 0.0 <= s2.spin_solutions[spin].dE_keV <= 100.0
            end
            @test s2.max_dE_chiral_window_keV <= 100.0

            # B(M1)/B(E2), odd-even staggering S(I), and Tonev Band 1 vs Band 2 B(E2) comparison
            @test length(s2.observables) == length(9:22)
            obs_9_20 = filter(o -> 9 <= o.spin <= 20, s2.observables)
            @test length(obs_9_20) == 12
            for obs in obs_9_20
                @test isfinite(obs.S1_MeV_per_hbar) && isfinite(obs.S2_MeV_per_hbar)
                @test obs.BM1_band1 > 0.0 && obs.BM1_band2 > 0.0
                @test obs.BE2_band1 > 0.0 && obs.BE2_band2 > 0.0
                @test 0.1 <= obs.BM1_over_BE2_band1 <= 35.0
                @test 0.1 <= obs.BM1_over_BE2_band2 <= 35.0
                @test isfinite(obs.BE2_band1_over_band2) && obs.BE2_band1_over_band2 > 0.0
                if 13 <= obs.spin <= 16
                    @test 5.0 <= obs.BM1_over_BE2_band1 <= 25.0
                    @test 5.0 <= obs.BM1_over_BE2_band2 <= 25.0
                    @test 0.7 <= obs.BE2_band1_over_band2 <= 1.5
                end
            end
            # Odd-even spin staggering alternation in the chiral/post-chiral regime (I = 17..20)
            obs_by_spin = Dict(o.spin => o for o in s2.observables)
            dS17_18 = obs_by_spin[18].S1_MeV_per_hbar - obs_by_spin[17].S1_MeV_per_hbar
            dS18_19 = obs_by_spin[19].S1_MeV_per_hbar - obs_by_spin[18].S1_MeV_per_hbar
            dS19_20 = obs_by_spin[20].S1_MeV_per_hbar - obs_by_spin[19].S1_MeV_per_hbar
            @test dS17_18 * dS18_19 < 0.0
            @test dS18_19 * dS19_20 < 0.0

            @testset "Stage 3: SVD-Free Audit, Ozaki-II CRT, Drazin & 3D AMP+GCM Whitening" begin
                # 1. Source & AST audit across ALL non-test .jl files in scripts/pr134_chirality/:
                #    ZERO calls/symbols to svd / svdvals / dgesdd / gesdd / opnorm(..., 2)
                jl_files = sort(filter(f -> endswith(f, ".jl") && f != "test_pr134_chirality.jl", readdir(@__DIR__)))
                @test !isempty(jl_files)
                for fname in jl_files
                    src_raw = read(joinpath(@__DIR__, fname), String)
                    code_lines = [replace(ln, r"#.*$" => "") for ln in split(src_raw, '\n')]
                    code_only = join(code_lines, '\n')
                    parsed = Meta.parseall(code_only)
                    @test isempty(_ast_banned_svd_symbols(parsed))
                    @test !occursin(r"\b(svd|svdvals|svdfact|dgesdd|gesdd|dgesvd|gesvd)\b"i, code_only)
                end

                # 2. Ozaki-II 15/16-modulus CRT GEMM & Garner reconstruction vs BigFloat reference
                @test length(OZAKI2_MODULI_16) == 16
                @test length(OZAKI2_MODULI_15) == 15
                @test OZAKI2_MODULI_16 == (256, 255, 253, 251, 247, 241, 239, 233,
                                           229, 227, 223, 211, 199, 197, 193, 191)

                for test_val in (Int128(0), Int128(1), Int128(-1), Int128(10)^18, -Int128(10)^18, Int128(7)^35, -Int128(7)^35)
                    res16 = [Int(mod(test_val, m)) for m in OZAKI2_MODULI_16]
                    @test garner_reconstruct(res16, collect(OZAKI2_MODULI_16)) == test_val
                    res15 = [Int(mod(test_val, m)) for m in OZAKI2_MODULI_15]
                    @test garner_reconstruct(res15, collect(OZAKI2_MODULI_15)) == test_val
                end

                rng3 = MersenneTwister(13403)
                A_crt = randn(rng3, 12, 16) .* (10.0 .^ rand(rng3, -3:3, 12, 16))
                B_crt = randn(rng3, 16, 10) .* (10.0 .^ rand(rng3, -3:3, 16, 10))
                C_ref = Float64.(BigFloat.(A_crt) * BigFloat.(B_crt))
                C_oz16 = ozaki2_crt_gemm(A_crt, B_crt; num_moduli=16)
                C_oz15 = ozaki2_crt_gemm(A_crt, B_crt; num_moduli=15)
                @test norm(C_oz16 .- C_ref) / max(1.0, norm(C_ref)) <= 1e-13
                @test norm(C_oz15 .- C_ref) / max(1.0, norm(C_ref)) <= 1e-13

                Ac_crt = A_crt .+ 1im .* randn(rng3, 12, 16)
                Bc_crt = B_crt .+ 1im .* randn(rng3, 16, 10)
                Cc_ref = ComplexF64.(BigFloat.(real.(Ac_crt)) * BigFloat.(real.(Bc_crt)) .-
                                     BigFloat.(imag.(Ac_crt)) * BigFloat.(imag.(Bc_crt)),
                                     BigFloat.(real.(Ac_crt)) * BigFloat.(imag.(Bc_crt)) .+
                                     BigFloat.(imag.(Ac_crt)) * BigFloat.(real.(Bc_crt)))
                Cc_oz = ozaki2_crt_gemm_complex(Ac_crt, Bc_crt; num_moduli=16)
                @test norm(Cc_oz .- Cc_ref) / max(1.0, norm(Cc_ref)) <= 1e-13

                # 2b) Mixed dynamic range [1e8, 1e-8] inside the same rows/cols
                A_mix = [1e8 1e-8 3.5e4 -2.2e-4; -5.0e-8 2.5e8 1.1e-3 7.7e3; 4.1 8.2e-8 -9.1e7 6.3e-2; 1.2e-7 -3.3e2 4.4e-6 1e8]
                B_mix = [1e-8 4.0e7 -1.5 2.0e-6; 3.0e8 -1e-8 5.5e3 -4.1e-7; -2.1e-3 6.2e5 1e8 1e-8; 8.4e2 -7.1e-5 3.3e-8 9.0e7]
                C_mix_ref = Float64.(BigFloat.(A_mix) * BigFloat.(B_mix))
                C_mix_oz16 = ozaki2_crt_gemm(A_mix, B_mix; num_moduli=16)
                C_mix_oz15 = ozaki2_crt_gemm(A_mix, B_mix; num_moduli=15)
                @test norm(C_mix_oz16 .- C_mix_ref) / max(1.0, norm(C_mix_ref)) <= 1e-13
                @test norm(C_mix_oz15 .- C_mix_ref) / max(1.0, norm(C_mix_ref)) <= 1e-13

                # 3. Drazin inverse regularization on symmetric KB singular & non-normal Jordan blocks
                # 3a) Symmetric Kato-Bruhat singular matrix
                Q_kb = Matrix(qr(randn(rng3, 6, 6)).Q)
                A_kb_sym = Q_kb * Diagonal([2.5, 1.2, 0.4, 0.05, 1e-12, 0.0]) * transpose(Q_kb)
                dr_kb = drazin_regularize(A_kb_sym; tol=1e-6)
                @test dr_kb.rank_core == 4
                @test dr_kb.n_singular == 2
                @test norm(dr_kb.A_core * dr_kb.A_nilp) <= 1e-13
                @test norm(dr_kb.A_nilp * dr_kb.A_core) <= 1e-13
                @test norm(dr_kb.A_D * dr_kb.A_nilp) <= 1e-13
                @test norm(dr_kb.A_core .+ dr_kb.A_nilp .- A_kb_sym) <= 1e-13
                @test norm(dr_kb.A_nilp^(dr_kb.index_k + 1)) <= 1e-13

                # 3b) Non-normal Jordan block of index 3 (non-zero nilpotent index > 1)
                J_blk = [
                    2.0  1.0  0.0  0.0  0.0;
                    0.0  3.0  0.0  0.0  0.0;
                    0.0  0.0  0.0  1.0  0.0;
                    0.0  0.0  0.0  0.0  1.0;
                    0.0  0.0  0.0  0.0  0.0;
                ]
                S_nn = [1.0 0.3 -0.2 0.1 0.0; 0.1 1.2 0.4 -0.1 0.2; -0.2 0.1 1.1 0.3 -0.2; 0.0 -0.2 0.2 1.3 0.1; 0.1 0.0 -0.1 0.2 0.9]
                A_nn = S_nn * J_blk * inv(S_nn)
                # tol=1e-4 separates O(eps^(1/3)) ~ 6e-6 Float64 Schur perturbation of 3x3 Jordan block
                dr_nn = drazin_regularize(A_nn; tol=1e-4)
                @test dr_nn.rank_core == 2
                @test dr_nn.n_singular == 3
                @test dr_nn.index_k == 3
                @test norm(dr_nn.A_core * dr_nn.A_nilp) <= 1e-13
                @test norm(dr_nn.A_nilp * dr_nn.A_core) <= 1e-13
                @test norm(dr_nn.A_D * dr_nn.A_nilp) <= 1e-13
                @test norm(dr_nn.A_core .+ dr_nn.A_nilp .- A_nn) <= 1e-13
                @test norm(dr_nn.A_nilp^dr_nn.index_k) <= 1e-13
                @test norm(dr_nn.A_D * A_nn * dr_nn.A_D .- dr_nn.A_D) <= 1e-12
                @test norm(A_nn * dr_nn.A_D .- dr_nn.A_D * A_nn) <= 1e-12
                @test norm((A_nn^(dr_nn.index_k + 1)) * dr_nn.A_D .- A_nn^dr_nn.index_k) <= 1e-12

                # 3c) Similarity-transformed 4x4 nilpotent Jordan block at DEFAULT tol
                J4 = [0.0 1.0 0.0 0.0; 0.0 0.0 1.0 0.0; 0.0 0.0 0.0 1.0; 0.0 0.0 0.0 0.0]
                S4 = [1.0 0.4 -0.2 0.1; -0.3 1.2 0.3 -0.15; 0.2 -0.1 1.1 0.35; -0.1 0.25 -0.2 0.9]
                A4 = S4 * J4 * inv(S4)
                dr4 = drazin_regularize(A4)
                @test dr4.rank_core == 0
                @test dr4.n_singular == 4
                @test dr4.index_k == 4
                @test norm(dr4.A_nilp^4) <= 1e-13
                @test norm(dr4.A_core) <= 1e-13
                @test norm(dr4.A_D) <= 1e-13
                @test norm(dr4.A_core .+ dr4.A_nilp .- A4) <= 1e-13

                # 4. SVD-free Newton-Schulz whitening + orthogonal gauge invariance + cond=1e10 ill-conditioning
                N_syn = Q_kb * Diagonal([1.5, 1.0, 0.6, 0.4, 1e-11, 0.0]) * transpose(Q_kb)
                wh_syn = ns_gcm_whiten(N_syn; eps_kb=1e-4, use_ozaki2=true)
                @test wh_syn.rank_kept == 4
                @test wh_syn.n_kato_bruhat_singular == 2
                @test wh_syn.mcweeny_idem_err <= 1e-14
                @test wh_syn.whitening_err_frob <= 1e-15
                @test wh_syn.whitening_err_ozaki2 <= 1e-14

                N_ill = Q_kb * Diagonal([1.0, 1e-3, 1e-6, 1e-10, 0.0, 0.0]) * transpose(Q_kb)
                wh_ill = ns_gcm_whiten(N_ill; eps_kb=1e-4, use_ozaki2=true)
                dr_ill = drazin_regularize(N_ill; abs_tol=1e-4 * max(1.0, norm(N_ill)))
                @test wh_ill.rank_kept == 2
                @test wh_ill.n_kato_bruhat_singular == 4
                @test wh_ill.mcweeny_idem_err <= 1e-14
                @test wh_ill.whitening_err_frob <= 5e-14
                @test wh_ill.drazin_pinv_match_err / max(1.0, norm(dr_ill.A_D)) <= 1e-12

                N_ill_10 = Q_kb * Diagonal([1.0, 1e-2, 1e-6, 1e-10, 0.0, 0.0]) * transpose(Q_kb)
                wh_ill_10 = ns_gcm_whiten(N_ill_10; eps_kb=1e-4, use_ozaki2=true)
                @test wh_ill_10.rank_kept == 2
                @test wh_ill_10.n_kato_bruhat_singular == 4
                @test wh_ill_10.mcweeny_idem_err <= 1e-14
                @test wh_ill_10.whitening_err_frob <= 1e-14
                @test wh_ill_10.drazin_pinv_match_err <= 1e-11

                U_gauge = Matrix(qr(randn(rng3, 6, 6)).Q)
                N_rot = 0.5 .* (U_gauge * N_syn * transpose(U_gauge) .+ transpose(U_gauge * N_syn * transpose(U_gauge)))
                wh_rot = ns_gcm_whiten(N_rot; eps_kb=1e-4, use_ozaki2=true)
                @test wh_rot.whitening_err_frob <= 1e-15
                @test norm(wh_rot.P_kept .- U_gauge * wh_syn.P_kept * transpose(U_gauge)) <= 1e-13
                @test norm(wh_rot.W .- U_gauge * wh_syn.W * transpose(U_gauge)) <= 1e-12

                # 5. End-to-end Stage 3: 3D TAC + Robledo Pfaffian 3D AMP+GCM + I=9..20 whitening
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
                @info "Stage 3 134Pr AMP+GCM summary" robledo_rank=s3.robledo_pfaffian_whitening.rank_kept max_whitening_err=s3.max_whitening_err_frob max_drazin_err=s3.max_drazin_err max_dE_cw_keV=s3.max_dE_chiral_window_keV runtime_s=s3.runtime_sec

                @test s3.n_tac_configs == 8
                @test s3.krein_max_idem_err <= 1e-12
                @test s3.krein_max_ph_err <= 1e-12
                @test s3.robledo_overlap_min_eig >= -1e-12
                @test s3.robledo_pfaffian_whitening.whitening_err_frob <= 1e-15
                @test s3.robledo_pfaffian_whitening.mcweeny_idem_err <= 1e-14
                @test s3.robledo_pfaffian_whitening.n_kato_bruhat_singular >= 1
                @test s3.max_whitening_err_frob <= 1e-15
                @test s3.max_drazin_err <= 1e-13
                @test s3.max_dE_chiral_window_keV <= 100.0
                # Stage 3 Robledo 3D-TAC AMP+GCM is genuinely distinct from Stage 2 PRM
                max_dE_diff_cw = maximum(abs(s3.spin_states[I].dE_keV - s2.spin_solutions[I].dE_keV) for I in 13:16)
                @test max_dE_diff_cw > 1e-3
                for spin in 9:20
                    st = s3.spin_states[spin]
                    @test st.dim_gcm == 10
                    @test st.rank_kept == 8
                    @test st.whitening_err_frob <= 1e-15
                    @test length(st.C_K_band1) == 2 * spin + 1
                    @test abs(norm(st.C_K_band1) - 1.0) <= 1e-12
                end

                @testset "Stage 4: Majorana Spin-Coherent Stars, chi_Maj2 & QGT Berry Phase" begin
                    s4 = run_stage4_diagnostics(s3, s2)
                    @info "Stage 4 134Pr Majorana + Berry summary" min_chi_maj2_cw=s4.min_chi_maj2_chiral_window coplanar=s4.coplanar_chi_maj2 perm_err=s4.max_perm_invariance_err vieta_err=s4.max_vieta_err Omega_bg=s4.qgt_berry.Omega_beta_gamma gamma_berry=s4.qgt_berry.gamma_berry_rad berry_pi_err=s4.qgt_berry.berry_pi_err

                    @test s4.max_perm_invariance_err <= 1e-13
                    @test s4.max_vieta_err <= 1e-11
                    @test s4.coplanar_chi_maj2 <= 1e-14
                    @test s4.min_chi_maj2_chiral_window > 0.0

                    for spin in 9:20
                        ma = s4.star_analyses_stage3[spin]
                        @test ma.n_stars == 2 * spin
                        @test length(ma.stars_s2) == 2 * spin
                        @test ma.max_unit_norm_err <= 1e-13
                        @test ma.vieta_poly_err <= 1e-11
                        @test ma.perm_invariance_err <= 1e-13
                        if 13 <= spin <= 16
                            @test ma.chi_maj2 > 0.0
                        end
                    end

                    # Independent S_{2I} permutation invariance test & tilted great-circle coplanar test
                    rng4 = MersenneTwister(13404)
                    stars_14 = s4.star_analyses_stage3[14].stars_s2
                    chi_ref = chi_maj_squared(stars_14)
                    for _ in 1:5
                        perm = randperm(rng4, length(stars_14))
                        @test abs(chi_maj_squared(stars_14[perm]) - chi_ref) <= 1e-13
                    end
                    Q_tilt = Matrix(qr(randn(rng4, 3, 3)).Q)
                    det(Q_tilt) < 0 && (Q_tilt[:, 1] .*= -1.0)
                    tilted_great_circle = [Q_tilt * [cos(2pi * k / 28), sin(2pi * k / 28), 0.0] for k in 1:28]
                    @test chi_maj_squared(tilted_great_circle) <= 1e-14

                    # High-multiplicity coplanar root test: P(z) = (z - 1)^28 at I = 14
                    I_m28 = 14
                    m28 = 2 * I_m28
                    cK_mult28 = Vector{ComplexF64}(undef, m28 + 1)
                    for d in 0:m28
                        K = d - I_m28
                        a_d = Float64(binomial(big(m28), big(d))) * (iseven(m28 - d) ? 1.0 : -1.0)
                        sgnK = iseven(abs(K)) ? 1.0 : -1.0
                        wK = sqrt(Float64(binomial(big(m28), big(I_m28 - K))))
                        cK_mult28[d + 1] = sgnK * a_d / wK
                    end
                    ma_mult28 = majorana_stars_from_state(cK_mult28, I_m28)
                    @test ma_mult28.chi_maj2 <= 1e-14
                    @test ma_mult28.vieta_poly_err <= 1e-12

                    # QGT metric, Berry curvature & 1044-dim 134Pr Berry phase:
                    # encircling conical intersection == pi (mod 2pi), contractible == 0 (mod 2pi)
                    Qmat = s4.qgt_berry.Q_metric
                    @test norm(Qmat .- transpose(Qmat)) <= 1e-13
                    @test eigmin(Symmetric(Qmat)) >= -1e-14
                    @test abs(s4.qgt_berry.Omega_beta_gamma) > 0.0
                    @test abs(mod2pi(s4.qgt_berry.gamma_berry_rad) - pi) <= 1e-3
                    @test s4.qgt_berry.berry_pi_err <= 1e-3
                    @test s4.qgt_berry.contractible_zero_err <= 1e-3

                    @testset "Stage 5: 5-Graded Transfer CAR Identity, Benchmarks & E2E Artifacts" begin
                        s5 = run_stage5_certification(s1, s2, s3, s4)
                        @info "Stage 5 134Pr Certification summary" car_chain_err=s5.transfer_verif.max_single_pair_chain_err staggering_alt=s5.bm1_be2_staggering_alternates mean_be2_1_2_prm=s5.mean_be2_ratio_cw_prm mean_be2_1_2_gcm=s5.mean_be2_ratio_cw_gcm

                        # 5-graded CAR single-vs-pair transfer chain identity
                        @test s5.transfer_verif.fock_dim == 64
                        @test s5.transfer_verif.max_car_anticomm_err <= 1e-13
                        @test s5.transfer_verif.max_single_pair_chain_err <= 1e-13
                        @test s5.transfer_verif.max_number_comm_err <= 1e-13
                        @test s5.transfer_verif.chp_same_sector_vanishing_err <= 1e-13
                        @test s5.transfer_verif.chp_opposite_sector_nonzero

                        # ENSDF / Starosta / Tonev benchmark table & observables
                        @test length(s5.comparison_table) == 12
                        @test s5.chiral_window_max_dE_prm_keV <= 100.0
                        @test s5.chiral_window_max_dE_gcm_keV <= 100.0
                        @test s5.chiral_window_min_abs_dE_exp_keV <= 50.0
                        @test s5.bm1_be2_staggering_alternates
                        @test s5.tonev_be2_band1_gt_band2_in_cw
                        @test 0.7 <= s5.mean_be2_ratio_cw_prm <= 1.5
                        @test 0.7 <= s5.mean_be2_ratio_cw_gcm <= 1.5
                        @test length(s5.cpc_summary_lines) == 5

                        # End-to-end runner & generated artifact schema checks
                        e2e = PR134E2ERunner.run_end_to_end()
                        @test isfile(e2e.report_path)
                        @test isfile(e2e.json_path)
                        report_txt = read(e2e.report_path, String)
                        json_txt = read(e2e.json_path, String)
                        @test !isempty(report_txt) && !isempty(json_txt)
                        for sect in ("STAGE 1", "STAGE 2 & STAGE 3", "STAGE 4", "STAGE 5")
                            @test occursin(sect, report_txt)
                        end
                        for key in ("\"nucleus\": \"134Pr\"", "\"stage1\"", "\"stage2\"", "\"stage3\"", "\"stage4\"", "\"stage5\"", "\"spin_table\"")
                            @test occursin(key, json_txt)
                        end
                    end
                end
            end
        end
    end
end

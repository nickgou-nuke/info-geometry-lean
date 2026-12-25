using Test
using LinearAlgebra

include(joinpath(@__DIR__, "WignerCharacterQRPA.jl"))
include(joinpath(@__DIR__, "WignerProjectionOzaki.jl"))
using .WignerCharacterQRPA
using .WignerProjectionOzaki

@testset "Wigner–Souriau Contraction & Erlangen 2.0 Projection Suite" begin

    # ==========================================================================
    # R3: Wigner Character & Souriau Contraction Engine (WignerCharacterQRPA)
    # ==========================================================================
    @testset "R3.1: Wigner SO(3)/SU(2) Character" begin
        # Exact character at zero rotation angle: χ^(J)(0) == 2J + 1
        for J in (0, 0.5, 1, 1.5, 2, 2.5, 5)
            @test wigner_character_so3(J, 0.0) == Float64(2 * J + 1)
            @test wigner_character_so3(J, -0.0) == Float64(2 * J + 1)
        end

        # Trivial representation J = 0 is identically 1
        for theta in (-2.4, -0.5, 0.0, 0.7, pi, 3.8)
            @test wigner_character_so3(0, theta) ≈ 1.0 atol=1e-14
        end

        # Closed-form characters for J = 1/2 and J = 1
        for theta in (-1.9, -0.4, 0.3, pi / 3, pi / 2, pi, 2.1)
            @test wigner_character_so3(0.5, theta) ≈ 2.0 * cos(theta / 2) atol=1e-13
            @test wigner_character_so3(1, theta) ≈ 1.0 + 2.0 * cos(theta) atol=1e-13
        end

        # Weyl character formula away from theta = 0 (mod 2π)
        for J in (0.5, 1, 1.5, 2, 5), theta in (0.25, 0.9, pi / 2, 2.3)
            weyl = sin((J + 0.5) * theta) / sin(theta / 2)
            @test wigner_character_so3(J, theta) ≈ weyl atol=1e-12
        end

        # Even parity and 2π shift behavior for integer vs half-integer spins
        for J in (0.5, 1, 1.5, 2), theta in (0.37, 1.25, 2.6)
            @test wigner_character_so3(J, -theta) ≈ wigner_character_so3(J, theta) atol=1e-13
            expected_shift = isinteger(J) ? wigner_character_so3(J, theta) : -wigner_character_so3(J, theta)
            @test wigner_character_so3(J, theta + 2 * pi) ≈ expected_shift atol=1e-12
        end

        # Negative / domain tests for invalid spins
        @test_throws ArgumentError wigner_character_so3(-0.5, 0.1)
        @test_throws ArgumentError wigner_character_so3(-1, 0.0)
        @test_throws ArgumentError wigner_character_so3(0.3, 0.1)
        @test_throws ArgumentError wigner_character_so3(1.25, 0.1)
    end

    @testset "R3.2: Wigner–Souriau Partition Function & Massieu–Planck Thermodynamics" begin
        energies = [0.0, 1.2, 2.5]
        spins = [0.0, 1.0, 2.0]
        T = 1.7

        # Zero cranking frequency ω = 0 matches character-weighted Boltzmann sum
        res0 = wigner_souriau_partition_function(energies, spins, T, [0.0, 0.0, 0.0])
        beta = 1.0 / T
        expected_Z0 = sum(wigner_character_so3(J, 0.0) * exp(-beta * E) for (E, J) in zip(energies, spins))
        @test res0.beta ≈ beta atol=1e-14
        @test res0.Z > 0
        @test res0.Z ≈ expected_Z0 rtol=1e-13
        @test res0.psi ≈ log(expected_Z0) rtol=1e-13
        @test res0.mean_spin ≈ 0.0 atol=1e-13
        @test norm(res0.mean_spin_vec) ≈ 0.0 atol=1e-13
        @test res0.entropy ≈ res0.psi + res0.beta * res0.mean_energy rtol=1e-13

        # Nonzero cranking vector ω and scalar overload consistency
        omega_vec = [0.3, -0.4, 1.2]
        omega_mag = norm(omega_vec)
        res_vec = wigner_souriau_partition_function(energies, spins, T, omega_vec)
        res_sca = wigner_souriau_partition_function(energies, spins, T, omega_mag)
        @test res_vec.Z > 0
        @test res_vec.Z ≈ res_sca.Z rtol=1e-13
        @test res_vec.psi ≈ log(res_vec.Z) rtol=1e-13
        @test res_vec.psi ≈ res_sca.psi rtol=1e-13
        @test res_vec.mean_energy ≈ res_sca.mean_energy rtol=1e-13
        @test res_vec.mean_spin ≈ res_sca.mean_spin rtol=1e-13
        @test res_vec.entropy ≈ res_sca.entropy rtol=1e-13
        @test res_vec.mean_spin_vec ≈ res_vec.mean_spin * (omega_vec / omega_mag) rtol=1e-13

        # Massieu–Planck thermodynamic identity: Ψ = S - β(⟨E⟩ - ‖ω‖⟨J⟩)
        @test res_vec.psi ≈ res_vec.entropy - res_vec.beta * (res_vec.mean_energy - omega_mag * res_vec.mean_spin) rtol=1e-13

        # Exact closed-form check on single J = 1 multiplet at E = 0
        res_j1 = wigner_souriau_partition_function([0.0], [1.0], 2.0, [0.0, 0.0, 0.8])
        bw = 0.5 * 0.8
        @test res_j1.Z ≈ exp(bw) + 1.0 + exp(-bw) rtol=1e-13
        @test res_j1.mean_spin ≈ (exp(bw) - exp(-bw)) / res_j1.Z rtol=1e-13

        # Convenience 2-argument signature
        res_kw = wigner_souriau_partition_function(T, omega_vec; energies=energies, spins=spins)
        @test res_kw.Z ≈ res_vec.Z rtol=1e-13
        @test res_kw.psi ≈ res_vec.psi rtol=1e-13

        # Finite-difference thermodynamic derivatives:
        # ∂Ψ/∂(βω) = ⟨J⟩ and ∂Ψ/∂(-β) = ⟨E⟩ - ‖ω‖⟨J⟩
        eps_fd = 1e-6
        res_w_plus = wigner_souriau_partition_function(energies, spins, T, omega_mag + eps_fd * T)
        res_w_minus = wigner_souriau_partition_function(energies, spins, T, omega_mag - eps_fd * T)
        dpsi_dbw = (res_w_plus.psi - res_w_minus.psi) / (2 * eps_fd)
        @test dpsi_dbw ≈ res_sca.mean_spin rtol=1e-7

        T_plus = 1.0 / (beta - eps_fd)
        T_minus = 1.0 / (beta + eps_fd)
        res_b_minus = wigner_souriau_partition_function(energies, spins, T_plus, omega_vec)
        res_b_plus = wigner_souriau_partition_function(energies, spins, T_minus, omega_vec)
        dpsi_dnegb = (res_b_minus.psi - res_b_plus.psi) / (2 * eps_fd)
        @test dpsi_dnegb ≈ res_vec.mean_energy - omega_mag * res_vec.mean_spin rtol=1e-7

        # Log-sum-exp stability for shifted large energies
        res_shift = wigner_souriau_partition_function([200.0, 200.5], [0.5, 1.5], 1.0, [0.0, 0.0, 0.25])
        @test isfinite(res_shift.psi)
        @test isfinite(res_shift.mean_energy)
        @test isfinite(res_shift.mean_spin)
        @test isfinite(res_shift.entropy)
        @test res_shift.psi ≈ res_shift.entropy - res_shift.beta * (res_shift.mean_energy - 0.25 * res_shift.mean_spin) rtol=1e-12

        # Negative / domain tests
        @test_throws DomainError wigner_souriau_partition_function(energies, spins, 0.0, omega_vec)
        @test_throws DomainError wigner_souriau_partition_function(energies, spins, -1.0, omega_vec)
        @test_throws Exception wigner_souriau_partition_function([0.0, 1.0], [0.0], T, omega_vec)
        @test_throws Exception wigner_souriau_partition_function(Float64[], Float64[], T, omega_vec)
        @test_throws Exception wigner_souriau_partition_function(energies, spins, T, [1.0, 2.0])
    end

    @testset "R3.3: Inönü–Wigner so(3) -> e(2) Contraction & Drazin Radical" begin
        deltas = [1e-1, 1e-2, 1e-3, 1e-4, 0.0]
        results = [inonu_wigner_e2_contraction(d) for d in deltas]

        for (d, r) in zip(deltas, results)
            # Drazin splitting structural & orthogonality identities
            n = size(r.M, 1)
            In = Matrix{Float64}(I, n, n)
            @test r.P_core * r.P_core ≈ r.P_core atol=1e-12
            @test r.Q_rad * r.Q_rad ≈ r.Q_rad atol=1e-12
            @test r.P_core + r.Q_rad ≈ In atol=1e-12
            @test r.P_core * r.Q_rad ≈ zeros(n, n) atol=1e-12
            @test r.Q_rad * r.P_core ≈ zeros(n, n) atol=1e-12
            @test r.M_core + r.N_rad ≈ r.M atol=1e-12
            @test r.M_core * r.N_rad ≈ zeros(n, n) atol=1e-12
            @test r.N_rad * r.M_core ≈ zeros(n, n) atol=1e-12
            @test r.M_D * r.N_rad ≈ zeros(n, n) atol=1e-12
            @test r.N_rad * r.M_D ≈ zeros(n, n) atol=1e-12
            @test r.M_D * r.M_core ≈ r.P_core atol=1e-12
            @test r.M_core * r.M_D ≈ r.P_core atol=1e-12
            @test r.rank_core == 2

            # Commutator antisymmetry and quadratic scaling O(Δ²)
            @test r.commutator + transpose(r.commutator) ≈ zeros(3, 3) atol=1e-14
            @test r.commutator_norm ≈ norm(r.commutator) atol=1e-14
            @test r.radical_sq_norm ≈ norm(r.N_rad * r.N_rad) atol=1e-14

            # Goldstone radical itself remains nontrivial (‖N_rad‖ ≥ 1)
            @test norm(r.N_rad) >= 1.0 - 1e-12
            @test r.delta_pairing == d
        end

        # Monotonic decay of commutator_norm and ‖N_rad^2‖ as Δ -> 0
        for i in 1:(length(deltas) - 1)
            @test results[i + 1].commutator_norm < results[i].commutator_norm
            @test results[i + 1].radical_sq_norm < results[i].radical_sq_norm
        end
        @test results[2].commutator_norm / results[1].commutator_norm ≈ 1e-2 rtol=1e-10
        @test results[end].commutator_norm == 0.0
        @test results[end].radical_sq_norm <= 1e-14

        # Custom M_input with complex conjugate core eigenvalues (±2i) + near-nilpotent Goldstone block
        M_custom = [
            0.0 -2.0 0.0 0.0;
            2.0  0.0 0.0 0.0;
            0.0  0.0 0.0 1.0;
            0.0  0.0 1e-6 0.0
        ]
        r_custom = inonu_wigner_e2_contraction(1e-3; tol=0.5, M_input=M_custom)
        @test r_custom.rank_core == 2
        @test r_custom.M_core * r_custom.N_rad ≈ zeros(4, 4) atol=1e-12
        @test norm(r_custom.N_rad * r_custom.N_rad) ≈ sqrt(2.0) * 1e-6 atol=1e-12
    end

    @testset "R3.4: Pauli–Lubanski Poincaré Casimirs" begin
        M_mass = 938.272
        c_light = 2.5
        J_vec = [1.0, -2.0, 2.0]
        J_sq_exact = dot(J_vec, J_vec)  # 9.0

        # Method A: rest-frame parameters with scalar and vector omega
        cas_a = extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec; omega=0.5)
        @test cas_a.C1 ≈ (M_mass * c_light)^2 rtol=1e-13
        @test cas_a.C2 ≈ (M_mass * c_light)^2 * J_sq_exact rtol=1e-13
        @test cas_a.J_sq ≈ J_sq_exact rtol=1e-13
        @test cas_a.C2 / cas_a.C1 ≈ J_sq_exact rtol=1e-13
        @test cas_a.I_TV ≈ sqrt(J_sq_exact) / 0.5 rtol=1e-13
        @test cas_a.P ≈ [M_mass * c_light, 0.0, 0.0, 0.0] atol=1e-12
        @test cas_a.W ≈ [0.0; M_mass * c_light .* J_vec] atol=1e-12

        cas_a_vec = extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec; omega=[0.0, 0.3, 0.4])
        @test cas_a_vec.I_TV ≈ sqrt(J_sq_exact) / 0.5 rtol=1e-13

        cas_override = extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec; I_TV_inv=0.25)
        @test cas_override.I_TV ≈ 4.0 rtol=1e-13

        # Method B: Lorentz-boosted 4-vectors preserve (C1, C2, J_sq)
        eta = 0.7
        ch, sh = cosh(eta), sinh(eta)
        L_boost = [
            ch  0.0 0.0 sh;
            0.0 1.0 0.0 0.0;
            0.0 0.0 1.0 0.0;
            sh  0.0 0.0 ch
        ]
        P_boost = L_boost * cas_a.P
        W_boost = L_boost * cas_a.W
        cas_b = extract_pauli_lubanski_casimirs(P_boost, W_boost; omega=0.5)
        @test cas_b.C1 ≈ cas_a.C1 rtol=1e-12
        @test cas_b.C2 ≈ cas_a.C2 rtol=1e-12
        @test cas_b.J_sq ≈ J_sq_exact rtol=1e-12
        @test cas_b.I_TV ≈ cas_a.I_TV rtol=1e-12

        # Method C: Symplectic Drazin radical moment-of-inertia extraction
        contr0 = inonu_wigner_e2_contraction(0.0)
        J_symp = [
            0.0  0.0  0.0  0.0;
            0.0  0.0  0.0  0.0;
            0.0  0.0  0.0 -1.0;
            0.0  0.0  1.0  0.0
        ]
        p_trial = [0.0, 0.0, 0.0, 0.5]
        cas_c = extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec, contr0.N_rad, J_symp, p_trial)
        @test cas_c.C1 ≈ (M_mass * c_light)^2 rtol=1e-13
        @test cas_c.C2 ≈ (M_mass * c_light)^2 * J_sq_exact rtol=1e-13
        @test cas_c.I_TV ≈ 4.0 rtol=1e-11

        # Negative / domain tests
        @test_throws DomainError extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec; omega=0.0)
        @test_throws DomainError extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec; omega=-0.5)
        @test_throws Exception extract_pauli_lubanski_casimirs([1.0, 1.0, 0.0, 0.0], [0.0, 1.0, 0.0, 0.0])
        @test_throws Exception extract_pauli_lubanski_casimirs(M_mass, c_light, J_vec, contr0.N_rad, J_symp, [0.0, 0.0, 1.0, 0.0])
    end

    # ==========================================================================
    # R4: Wigner D-Matrix Angular Momentum Projection (WignerProjectionOzaki)
    # ==========================================================================
    @testset "R4.1: Wigner Small-d Matrix" begin
        betas = [0.0, 0.35, pi / 3, pi / 2, 2.2, pi]

        # J = 0 special case
        for b in betas
            @test wigner_d_small(0, 0, 0, b) ≈ 1.0 atol=1e-14
        end

        # J = 1/2 closed-form special cases
        for b in betas
            @test wigner_d_small(0.5, 0.5, 0.5, b) ≈ cos(b / 2) atol=1e-13
            @test wigner_d_small(0.5, 0.5, -0.5, b) ≈ -sin(b / 2) atol=1e-13
            @test wigner_d_small(0.5, -0.5, 0.5, b) ≈ sin(b / 2) atol=1e-13
            @test wigner_d_small(0.5, -0.5, -0.5, b) ≈ cos(b / 2) atol=1e-13
        end

        # J = 1 closed-form special cases
        for b in betas
            @test wigner_d_small(1, 0, 0, b) ≈ cos(b) atol=1e-13
            @test wigner_d_small(1, 1, 1, b) ≈ 0.5 * (1 + cos(b)) atol=1e-13
            @test wigner_d_small(1, 1, -1, b) ≈ 0.5 * (1 - cos(b)) atol=1e-13
            @test wigner_d_small(1, 1, 0, b) ≈ -sin(b) / sqrt(2) atol=1e-13
        end

        # J = 2 closed-form special cases
        for b in betas
            @test wigner_d_small(2, 0, 0, b) ≈ 0.5 * (3 * cos(b)^2 - 1) atol=1e-13
            @test wigner_d_small(2, 2, 2, b) ≈ cos(b / 2)^4 atol=1e-13
            @test wigner_d_small(2, 2, -2, b) ≈ sin(b / 2)^4 atol=1e-13
            @test wigner_d_small(2, 2, 0, b) ≈ sqrt(3 / 8) * sin(b)^2 atol=1e-13
            @test wigner_d_small(2, 1, 0, b) ≈ -sqrt(3 / 2) * sin(b) * cos(b) atol=1e-13
        end

        # β = 0 identity and out-of-bounds zero return
        for J in (0, 0.5, 1, 1.5, 2, 3.5)
            ms = collect(-J:1.0:J)
            for M in ms, K in ms
                @test wigner_d_small(J, M, K, 0.0) ≈ (M == K ? 1.0 : 0.0) atol=1e-13
            end
            @test wigner_d_small(J, J + 1, 0.0 + (isinteger(J) ? 0.0 : 0.5), 0.7) == 0.0
        end

        # Symmetry relations & orthogonal matrix property d' * d == I up to J = 7/2
        beta_test = 0.73
        for J in (0, 0.5, 1, 1.5, 2, 2.5, 3, 3.5)
            ms = collect(-J:1.0:J)
            dim = length(ms)
            d_mat = [wigner_d_small(J, M, K, beta_test) for M in ms, K in ms]
            @test d_mat' * d_mat ≈ Matrix{Float64}(I, dim, dim) atol=1e-12
            @test d_mat * d_mat' ≈ Matrix{Float64}(I, dim, dim) atol=1e-12
            for M in ms, K in ms
                sign_mk = (-1)^Int(round(M - K))
                @test wigner_d_small(J, M, K, beta_test) ≈ sign_mk * wigner_d_small(J, K, M, beta_test) atol=1e-13
                @test wigner_d_small(J, M, K, beta_test) ≈ sign_mk * wigner_d_small(J, -M, -K, beta_test) atol=1e-13
            end
        end

        # Negative tests for invalid quantum numbers
        @test_throws ArgumentError wigner_d_small(-0.5, 0.0, 0.0, 0.5)
        @test_throws ArgumentError wigner_d_small(0.3, 0.3, 0.3, 0.5)
        @test_throws ArgumentError wigner_d_small(1, 0.5, 0.0, 0.5)
        @test_throws ArgumentError wigner_d_small(0.5, 0.0, 0.5, 0.5)
    end

    @testset "R4.2: Wigner Full D-Matrix Unitarity & Composition" begin
        alpha, beta, gamma = 0.4, 1.1, -0.7
        for J in (0.5, 1, 1.5, 2, 3)
            ms = collect(-J:1.0:J)
            dim = length(ms)
            D_id = [wigner_D_large(J, M, K, 0.0, 0.0, 0.0) for M in ms, K in ms]
            @test D_id ≈ Matrix{ComplexF64}(I, dim, dim) atol=1e-13

            D_mat = [wigner_D_large(J, M, K, alpha, beta, gamma) for M in ms, K in ms]
            @test D_mat' * D_mat ≈ Matrix{ComplexF64}(I, dim, dim) atol=1e-12
            @test D_mat * D_mat' ≈ Matrix{ComplexF64}(I, dim, dim) atol=1e-12

            # Pure Y-rotations compose additively: D(0, β1, 0) * D(0, β2, 0) = D(0, β1 + β2, 0)
            b1, b2 = 0.31, 0.87
            Dy1 = [wigner_D_large(J, M, K, 0.0, b1, 0.0) for M in ms, K in ms]
            Dy2 = [wigner_D_large(J, M, K, 0.0, b2, 0.0) for M in ms, K in ms]
            Dy12 = [wigner_D_large(J, M, K, 0.0, b1 + b2, 0.0) for M in ms, K in ms]
            @test Dy1 * Dy2 ≈ Dy12 atol=1e-12
        end
    end

    @testset "R4.3: Euler Angle Quadrature Grid" begin
        grid_def = generate_euler_grid()
        @test length(grid_def.points) == 12 * 10 * 12
        @test length(grid_def.weights) == length(grid_def.points)

        for (na, nb, ng) in ((4, 3, 4), (8, 6, 8), (10, 8, 10))
            g = generate_euler_grid(na, nb, ng)
            @test length(g.alphas) == na
            @test length(g.betas) == nb
            @test length(g.gammas) == ng
            @test length(g.points) == na * nb * ng
            @test length(g.weights) == na * nb * ng

            @test sum(g.w_alpha) ≈ 1.0 atol=1e-14
            @test sum(g.w_beta) ≈ 1.0 atol=1e-14
            @test sum(g.w_gamma) ≈ 1.0 atol=1e-14
            @test sum(g.weights) ≈ 1.0 atol=1e-13

            @test all(0 .< g.alphas .< 2 * pi)
            @test all(0 .< g.betas .< pi)
            @test all(0 .< g.gammas .< 2 * pi)
            @test all(g.w_beta .> 0)

            # Gauss–Legendre exactness for (1/2) ∫_0^π cos^k(β) sin(β) dβ, k <= 2*nb - 1
            for k in 0:(2 * nb - 1)
                quad_val = sum(g.w_beta .* (cos.(g.betas) .^ k))
                exact_val = isodd(k) ? 0.0 : 1.0 / (k + 1)
                @test quad_val ≈ exact_val atol=1e-12
            end
        end

        @test_throws DomainError generate_euler_grid(0, 4, 4)
        @test_throws DomainError generate_euler_grid(4, 0, 4)
        @test_throws DomainError generate_euler_grid(4, 4, -2)
    end

    @testset "R4.4: Ozaki Angular Momentum Projection" begin
        grid = generate_euler_grid(8, 8, 8)
        J0, M0, K0 = 2, 1, -1
        E0 = -12.345

        N_pure = [wigner_D_large(J0, M0, K0, a, b, g) for (a, b, g) in grid.points]
        H_pure = E0 .* N_pure

        # Exact recovery on matched quantum numbers (Ozaki and standard summation)
        proj_oz = project_angular_momentum_ozaki(J0, M0, K0, N_pure, H_pure, grid; use_ozaki=true)
        proj_std = project_angular_momentum_ozaki(J0, M0, K0, N_pure, H_pure, grid; use_ozaki=false)
        @test proj_oz.norm_factor == Float64(2 * J0 + 1)
        @test proj_oz.norm_kernel ≈ 1.0 + 0.0im atol=1e-12
        @test proj_oz.ham_kernel ≈ ComplexF64(E0) atol=1e-11
        @test proj_oz.energy ≈ E0 atol=1e-11
        @test proj_std.norm_kernel ≈ 1.0 + 0.0im atol=1e-12
        @test proj_std.energy ≈ E0 atol=1e-12

        # 5-argument norm-only convenience method
        proj_norm_only = project_angular_momentum_ozaki(J0, M0, K0, N_pure, grid)
        @test proj_norm_only.norm_kernel ≈ 1.0 + 0.0im atol=1e-12
        @test proj_norm_only.energy ≈ 1.0 atol=1e-12

        # Orthogonal rejection across different M, K, and J
        for (J_other, M_other, K_other) in ((2, 0, -1), (2, 1, 0), (1, 1, -1), (3, 1, -1))
            proj_orth = project_angular_momentum_ozaki(J_other, M_other, K_other, N_pure, H_pure, grid)
            @test abs(proj_orth.norm_kernel) < 1e-12
            @test abs(proj_orth.ham_kernel) < 1e-11
            @test isnan(proj_orth.energy)
        end

        # Multi-J superposition state extraction
        c0, c1, c2 = 0.2, 0.5, 0.3
        e0, e1, e2 = -5.0, -2.0, 4.5
        D0 = [wigner_D_large(0, 0, 0, a, b, g) for (a, b, g) in grid.points]
        D1 = [wigner_D_large(1, 1, 0, a, b, g) for (a, b, g) in grid.points]
        D2 = [wigner_D_large(2, -1, 2, a, b, g) for (a, b, g) in grid.points]
        N_mix = c0 .* D0 .+ c1 .* D1 .+ c2 .* D2
        H_mix = (c0 * e0) .* D0 .+ (c1 * e1) .* D1 .+ (c2 * e2) .* D2

        p0 = project_angular_momentum_ozaki(0, 0, 0, N_mix, H_mix, grid)
        p1 = project_angular_momentum_ozaki(1, 1, 0, N_mix, H_mix, grid)
        p2 = project_angular_momentum_ozaki(2, -1, 2, N_mix, H_mix, grid)
        @test p0.norm_kernel ≈ c0 atol=1e-12
        @test p0.energy ≈ e0 atol=1e-11
        @test p1.norm_kernel ≈ c1 atol=1e-12
        @test p1.energy ≈ e1 atol=1e-11
        @test p2.norm_kernel ≈ c2 atol=1e-12
        @test p2.energy ≈ e2 atol=1e-11

        # Half-integer spin projection & orthogonality
        E_half = -7.25
        N_half = [wigner_D_large(1.5, 0.5, -0.5, a, b, g) for (a, b, g) in grid.points]
        H_half = E_half .* N_half
        p_half = project_angular_momentum_ozaki(1.5, 0.5, -0.5, N_half, H_half, grid)
        p_half_orth = project_angular_momentum_ozaki(0.5, 0.5, -0.5, N_half, H_half, grid)
        @test p_half.norm_kernel ≈ 1.0 + 0.0im atol=1e-12
        @test p_half.energy ≈ E_half atol=1e-11
        @test abs(p_half_orth.norm_kernel) < 1e-12

        # Dynamic-range cancellation stress test with Ozaki slicing
        grid_dr = generate_euler_grid(10, 10, 10)
        D_sig = [wigner_D_large(1, 0, 0, a, b, g) for (a, b, g) in grid_dr.points]
        D_noise = [wigner_D_large(3, 0, 0, a, b, g) for (a, b, g) in grid_dr.points]
        E_sig = -3.75
        N_dr = D_sig .+ 1e8 .* D_noise
        H_dr = E_sig .* D_sig .+ (1e8 * 10.0) .* D_noise
        p_dr = project_angular_momentum_ozaki(1, 0, 0, N_dr, H_dr, grid_dr; use_ozaki=true, num_slices=4, slice_bits=20)
        @test p_dr.norm_kernel ≈ 1.0 + 0.0im atol=1e-6
        @test p_dr.energy ≈ E_sig atol=1e-5

        # Negative / length-mismatch validation
        @test_throws Exception project_angular_momentum_ozaki(0, 0, 0, N_pure[1:end-1], H_pure, grid)
        @test_throws Exception project_angular_momentum_ozaki(0, 0, 0, N_pure, H_pure[1:end-1], grid)
    end

end

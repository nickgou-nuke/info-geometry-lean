# test_ge64_jun45_engine_interface.jl
# Verification harness for Ge64JUN45EngineInterface.jl:
# 1. Combinatorial 64Ge JUN45 dimensions (53,509,225 unconstrained; 1,831,531 for M=0, pi=+)
# 2. KSHELL .snt parse/write round-trip and mass-scaling / BIGSTICK exponent guard
# 3. Gate 1: Sparse M-scheme Slater Hamiltonian == CAR quadratic scattering polynomial (< 1e-12)
# 4. Gate 2: Full-Fock collective Pauli commutator identity [B_mu, B_nu†] (< 1e-12)
# 5. Gate 3: Overlap-aware Soloviev generalized eigenproblem, radical elimination, Feshbach,
#            and effective transition strength identities (< 1e-12)

using Test
using LinearAlgebra
using SparseArrays

include("Ge64JUN45EngineInterface.jl")
using .Ge64JUN45EngineInterface

@testset "Ge64JUN45EngineInterface" begin
    @testset "1. 64Ge JUN45 Combinatorial Dimensions & SPEs" begin
        counts = count_m_parity_dimensions(JUN45_VALENCE_SUBSHELLS, 4, 4)
        @test counts.total_unconstrained == big(53_509_225)
        @test counts.pos_parity_M0 == big(1_831_531)
        @test counts.neg_parity_M0 > 0
        @test sum(s.twice_j + 1 for s in JUN45_VALENCE_SUBSHELLS) == 22

        info = jun45_valence_orbitals()
        @test length(info.orbitals) == 44
        @test count(==(:proton), info.species) == 22
        @test count(==(:neutron), info.species) == 22

        sf64 = jun45_mass_scale(64)
        @test isapprox(sf64, (64.0 / 58.0)^(-0.3); atol=1e-14)
        conv = kshell_to_bigstick_scale(64, 58, -0.3)
        @test isapprox(conv.scale_factor, sf64; atol=1e-14)
        @test isapprox(conv.bigstick_exponent, 0.3; atol=1e-14)
    end

    @testset "2. KSHELL .snt Round-Trip & Cross-Engine Basis Enumeration" begin
        # Two shells per species: p3/2 and p1/2 (6 proton + 6 neutron = 12 m-orbitals)
        sample_snt = """
        ! Synthetic p3/2 + p1/2 p-n test .snt matching KSHELL schema
         2  2  28  28
         1  1  1  3  -1
         2  1  1  1  -1
         3  1  1  3   1
         4  1  1  1   1
         4  0
         1  1  -9.82800
         2  2  -7.83880
         3  3  -9.82800
         4  4  -7.83880
         5  1  58  -0.300000
         1  1  1  1  0  -1.45000
         1  1  1  1  2  -0.32000
         3  3  3  3  0  -1.45000
         1  3  1  3  1  -0.75000
         1  3  2  4  1   0.41000
        """
        spec1 = parse_snt(sample_snt)
        @test spec1.n_p_orb == 2 && spec1.n_n_orb == 2
        @test spec1.z_core == 28 && spec1.n_core == 28
        @test length(spec1.tbme) == 5
        @test isapprox(spec1.obme[1, 1], -9.82800; atol=1e-12)

        text2 = write_snt(spec1)
        spec2 = parse_snt(text2)
        @test spec2.shell_twice_j == spec1.shell_twice_j
        @test spec2.shell_l == spec1.shell_l
        @test spec2.tbme == spec1.tbme
        @test norm(spec2.obme - spec1.obme) <= 1e-14
    end

    @testset "3. Gate 1: Sparse M-Scheme Hamiltonian == CAR Scattering Polynomial" begin
        # Compact tractable p-n test model: two J=1/2 shells (1p1/2 p + 1p1/2 n -> 4 modes)
        # and two-shell J=3/2 proton + J=1/2 neutron (4 + 2 = 6 modes)
        # First test 4-mode p1/2 + n1/2 (1p1/2^2, 1n1/2^2, etc.) and then 6-mode p3/2 + p1/2 + n1/2
        snt_6 = """
        ! 6-mode tractable p-n check (p3/2 + n1/2 = 4 + 2 = 6 modes)
         1  1  28  28
         1  1  1  3  -1
         2  1  1  1   1
         2  0
         1  1  -9.82800
         2  2  -7.83880
         4  1  58  -0.300000
         1  1  1  1  0  -1.30000
         1  1  1  1  2  -0.25000
         2  2  2  2  0  -0.90000
         1  2  1  2  1  -0.65000
        """
        spec = parse_snt(snt_6)
        orbitals, obme_m, V_m = Ge64JUN45EngineInterface.snt_to_m_scheme(spec, 64)
        M = length(orbitals)
        @test M == 6

        # Build full 2^M CAR scattering Hamiltonian
        H_car = build_car_scattering_hamiltonian(obme_m, V_m)
        @test norm(H_car - H_car') <= 1e-12

        # Check Z_val = 2, N_val = 1, 2M = 1, pi = (-1)^(1+1+1) = -1 sector
        basis_2p1n = build_m_parity_basis(orbitals, spec.shell_l, spec.n_p_orb, 2, 1, 1, -1)
        @test !isempty(basis_2p1n)
        H_sp = build_sparse_m_scheme_hamiltonian(basis_2p1n, obme_m, V_m)
        @test norm(Matrix(H_sp) - Matrix(H_sp)') <= 1e-12

        # Extract identical basis slice from full Fock CAR matrix (mask -> Int(mask)+1)
        idx_car = [Int(m) + 1 for m in basis_2p1n]
        H_car_slice = H_car[idx_car, idx_car]
        @test norm(Matrix(H_sp) - H_car_slice) <= 1e-12

        # Check Hermiticity & random vector action agreement
        rng_v = ComplexF64[sin(1.3k) + 0.2im * cos(0.7k) for k in 1:length(basis_2p1n)]
        @test norm(apply_sparse_hamiltonian(H_sp, rng_v) - H_car_slice * rng_v) <= 1e-12

        # Also check even-particle Z_val = 2, N_val = 2, 2M = 0, pi = +1 sector
        basis_2p2n = build_m_parity_basis(orbitals, spec.shell_l, spec.n_p_orb, 2, 2, 0, 1)
        @test !isempty(basis_2p2n)
        H_sp2 = build_sparse_m_scheme_hamiltonian(basis_2p2n, obme_m, V_m)
        idx_car2 = [Int(m) + 1 for m in basis_2p2n]
        @test norm(Matrix(H_sp2) - H_car[idx_car2, idx_car2]) <= 1e-12

        # Additional 8-mode check: p3/2(4) + n3/2(4), Z_val=2, N_val=2, 2M=0, pi=+1
        snt_8 = """
         1  1  28  28
         1  1  1  3  -1
         2  1  1  3   1
         2  0
         1  1  -9.82800
         2  2  -8.70870
         5  1  58  -0.300000
         1  1  1  1  0  -1.45000
         1  1  1  1  2  -0.32000
         2  2  2  2  0  -1.25000
         1  2  1  2  1  -0.75000
         1  2  1  2  3  -0.18000
        """
        spec8 = parse_snt(snt_8)
        orbs8, ob8, V8 = Ge64JUN45EngineInterface.snt_to_m_scheme(spec8, 64)
        @test length(orbs8) == 8
        H_car8 = build_car_scattering_hamiltonian(ob8, V8)
        basis8 = build_m_parity_basis(orbs8, spec8.shell_l, spec8.n_p_orb, 2, 2, 0, 1)
        H_sp8 = build_sparse_m_scheme_hamiltonian(basis8, ob8, V8)
        idx8 = [Int(m) + 1 for m in basis8]
        @test norm(Matrix(H_sp8) - H_car8[idx8, idx8]) <= 1e-12
    end

    @testset "4. Gate 2: Collective Antisymmetric Pair Pauli Commutator" begin
        M = 6
        A1 = ComplexF64[sin(0.5i + 1.1j) + 0.3im * (i - j) for i in 1:M, j in 1:M]
        A2 = ComplexF64[cos(0.7i - 0.9j) + 0.4im * sin(i - j) for i in 1:M, j in 1:M]
        Fμ = A1 - transpose(A1)
        Fν = A2 - transpose(A2)
        res_same = collective_pair_commutator_residual(Fμ, Fμ)
        res_cross = collective_pair_commutator_residual(Fμ, Fν)
        @test res_same <= 1e-12
        @test res_cross <= 1e-12
    end

    @testset "5. Gate 3: Overlap-Aware Soloviev, Radical Quotient, Feshbach & Transitions" begin
        # Build a 6x6 Hermitian Hamiltonian on a small CI block
        H = Hermitian([
            -3.2   0.45  0.12 -0.08  0.22  0.05;
             0.45 -2.1   0.33  0.14 -0.11  0.19;
             0.12  0.33 -1.4   0.27  0.09 -0.15;
            -0.08  0.14  0.27 -0.6   0.31  0.12;
             0.22 -0.11  0.09  0.31  0.3  -0.21;
             0.05  0.19 -0.15  0.12 -0.21  1.4
        ])
        # Non-orthogonal redundant 6x5 collective configuration map B (column 4 = 0.7 col1 - 0.3 col2, column 5 linearly dependent)
        c1 = [1.0, 0.4, -0.2, 0.1, 0.0, 0.05]
        c2 = [-0.2, 0.9, 0.3, -0.15, 0.2, 0.0]
        c3 = [0.1, -0.2, 1.1, 0.35, -0.1, 0.15]
        c4 = 0.7 .* c1 .- 0.3 .* c2
        c5 = [0.0, 0.1, 0.2, 0.8, 0.5, -0.1]
        B = hcat(c1, c2, c3, c4, c5)

        sol = solve_overlap_eigenproblem(Matrix(H), B; tol=1e-12)
        @test sol.rank == 4  # exact rank 4 inside 5 collective coordinates (1D radical)
        @test sol.whitening_error <= 1e-12
        @test maximum(sol.generalized_residuals) <= 1e-12

        # Verify zero-overlap nullspace vector coincides with ker B
        F_G = eigen(Hermitian(sol.overlap_matrix))
        null_vec = F_G.vectors[:, 1]
        @test abs(F_G.values[1]) <= 1e-12
        @test norm(B * null_vec) <= 1e-12

        # Exact Feshbach effective Hamiltonian H_eff(E) eigenvalue recovery:
        # for true eigenvalue E of H, det(H_eff(E) - E*I) = 0
        evals_full = eigvals(H)
        E_target = evals_full[1]
        P_idx = [1, 2]
        Q_idx = [3, 4, 5, 6]
        H_eff = feshbach_effective_hamiltonian(Matrix(H), P_idx, Q_idx, E_target)
        evals_eff = real.(eigvals(Hermitian(H_eff)))
        @test minimum(abs.(evals_eff .- E_target)) <= 1e-12

        # Normalized effective transition strength identity
        O = ComplexF64[sin(0.3i + 0.5j) + 0.1im * (i - j) for i in 1:6, j in 1:6]
        O = 0.5 * (O + O')
        Omega_i = B[:, 1:4]
        Omega_f = B[:, [1, 3, 5]]
        x_i = [0.6, -0.4, 0.3, 0.2]
        x_f = [0.5, 0.7, -0.2]
        tr_res = effective_transition_strength(O, Omega_i, Omega_f, x_i, x_f)
        @test tr_res.residual <= 1e-14
        @test tr_res.direct_strength > 0
    end
end

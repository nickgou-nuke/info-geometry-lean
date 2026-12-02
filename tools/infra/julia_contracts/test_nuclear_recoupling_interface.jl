# test_nuclear_recoupling_interface.jl
# Executes Stage 4's four mandatory physical verification gates for NuclearRecouplingInterface.jl:
# 1. Hermiticity (including rejection of non-Hermitian / Pauli-violating inputs)
# 2. Particle-number conservation [H_full, N] = 0 across the full 2^M Fock space
# 3. Angular-momentum conservation [H, Jz] = 0, [H, J^2] = 0, and exact (2J+1) multiplets (A=2, A=3)
# 4. Exact interaction normalization (A=2 FCI matches J-scheme NAS blocks, zero factor-of-2/4 error)
#    and Pandya 6j involution verification.

using Test
using LinearAlgebra

include("NuclearRecouplingInterface.jl")
using .NuclearRecouplingInterface
using .NuclearRecouplingInterface.SU2SpinNetwork: triangle_ok, wigner6j

@inline _neg1(n::Int) = iseven(n) ? 1.0 : -1.0

@testset "Stage 4: Nuclear Recoupling Interface & 4 Physical Gates" begin
    @testset "Gate 1 (Invalid Input Rejection): non-Hermitian & Pauli-violating inputs fail" begin
        shells_1 = [3] # j = 3/2
        bad_nonherm(a, b, c, d, tJ) = (a == 1 && b == 1 && c == 1 && d == 1 && tJ == 0) ? (1.0 + 0.5im) : 0.0
        @test_throws DomainError validate_j_scheme(shells_1, bad_nonherm)

        bad_pauli(a, b, c, d, tJ) = (a == 1 && b == 1 && c == 1 && d == 1 && tJ == 2) ? 1.0 : 0.0
        @test_throws DomainError validate_j_scheme(shells_1, bad_pauli)

        shells_2 = [1, 3] # j_1 = 1/2, j_2 = 3/2
        bad_exchange(a, b, c, d, tJ) = (a == 1 && b == 2 && c == 1 && d == 2 && tJ == 2) ? 1.0 : 0.0 # forgot ba entry!
        @test_throws DomainError validate_j_scheme(shells_2, bad_exchange)
    end

    @testset "Single-j (j=3/2) pairing interaction: all 4 physical gates" begin
        shells = [3] # 2j = 3 -> M = 4 orbitals
        orbitals = build_orbitals(shells)
        eps_shell = [0.4]
        G_pair = 1.75
        v_j2 = 0.65
        function V_nas_single(a, b, c, d, tJ)
            tJ == 0 && return ComplexF64(-G_pair)
            tJ == 4 && return ComplexF64(v_j2)
            return 0.0 + 0.0im
        end

        V_m = decouple_j_to_m_scheme(orbitals, shells, V_nas_single)
        basis2, H2 = build_fci_hamiltonian(orbitals, eps_shell, V_m, 2)
        @test length(basis2) == 6 # C(4,2) = 6 = (J=0: 1) + (J=2: 5)

        # Gate 1: Hermiticity
        @test norm(H2 - H2') < 1e-13

        # Gate 2: Full Fock [H, N] = 0
        H_full, N_op = build_full_fock_hamiltonian_and_number(orbitals, eps_shell, V_m)
        @test norm(H_full - H_full') < 1e-13
        @test norm(H_full * N_op - N_op * H_full) < 1e-13

        # Gate 3: Angular momentum conservation & J(J+1) eigenvalues
        Jz, _, _, Jsq = build_angular_momentum_operators(orbitals, 2)
        @test norm(H2 * Jz - Jz * H2) < 1e-13
        @test norm(H2 * Jsq - Jsq * H2) < 1e-13
        j2_eigs = sort(real.(eigvals(Hermitian(Jsq))))
        @test j2_eigs ≈ vcat([0.0], fill(6.0, 5)) atol=1e-12

        # Gate 4: Exact interaction normalization (1*J=0 at 2*0.4 - G, 5*J=2 at 2*0.4 + v_j2)
        fci_eigs = sort(real.(eigvals(Hermitian(H2))))
        expected_single = sort(vcat([2 * 0.4 - G_pair], fill(2 * 0.4 + v_j2, 5)))
        @test fci_eigs ≈ expected_single atol=1e-12
    end

    @testset "Two-shell (j1=1/2, j2=3/2) generic interaction: A=2 and A=3 physical gates" begin
        shells = [1, 3] # M = 2 + 4 = 6 orbitals
        orbitals = build_orbitals(shells)
        eps_shell = [-1.2, 0.7]

        # Define arbitrary Hermitian canonical table for (a <= b, c <= d) then enforce exact exchange symmetry
        canon_V = Dict{Tuple{Int,Int,Int,Int,Int},ComplexF64}()
        # J=0 (twice_J=0): pairs (1,1), (2,2)
        canon_V[(1, 1, 1, 1, 0)] = -1.4
        canon_V[(2, 2, 2, 2, 0)] = -0.9
        canon_V[(1, 1, 2, 2, 0)] = -0.55 + 0.15im
        canon_V[(2, 2, 1, 1, 0)] = -0.55 - 0.15im
        # J=1 (twice_J=2): only (1,2)
        canon_V[(1, 2, 1, 2, 2)] = 0.85
        # J=2 (twice_J=4): pairs (1,2), (2,2)
        canon_V[(1, 2, 1, 2, 4)] = -0.35
        canon_V[(2, 2, 2, 2, 4)] = 0.42
        canon_V[(1, 2, 2, 2, 4)] = 0.28 - 0.11im
        canon_V[(2, 2, 1, 2, 4)] = 0.28 + 0.11im

        function V_nas_two(a, b, c, d, tJ)
            sgn = 1.0
            aa, bb = a, b
            if aa > bb
                aa, bb = bb, aa
                sgn *= _neg1(div(shells[a] + shells[b] - tJ, 2) + 1)
            end
            cc, dd = c, d
            if cc > dd
                cc, dd = dd, cc
                sgn *= _neg1(div(shells[c] + shells[d] - tJ, 2) + 1)
            end
            return sgn * get(canon_V, (aa, bb, cc, dd, tJ), 0.0 + 0.0im)
        end

        V_m = decouple_j_to_m_scheme(orbitals, shells, V_nas_two)

        # Gate 2: Full 2^6 = 64-dim Fock space [H_full, N] = 0
        H_full, N_op = build_full_fock_hamiltonian_and_number(orbitals, eps_shell, V_m)
        @test norm(H_full - H_full') < 1e-12
        @test norm(H_full * N_op - N_op * H_full) < 1e-12

        # A = 2 checks (dim = C(6,2) = 15 = 1 + 1 + 3 + 5 + 5)
        basis2, H2 = build_fci_hamiltonian(orbitals, eps_shell, V_m, 2)
        @test length(basis2) == 15
        @test norm(H2 - H2') < 1e-12

        Jz2, _, _, Jsq2 = build_angular_momentum_operators(orbitals, 2)
        @test norm(H2 * Jz2 - Jz2 * H2) < 1e-12
        @test norm(H2 * Jsq2 - Jsq2 * H2) < 1e-12

        # Gate 4: Compare 15 FCI eigenvalues directly against J-scheme block diagonalization!
        blocks = direct_j_scheme_blocks(shells, eps_shell, V_nas_two)
        expected_A2 = Float64[]
        for (tJ, evals) in blocks
            mult = tJ + 1 # 2J + 1
            for e in evals
                append!(expected_A2, fill(e, mult))
            end
        end
        sort!(expected_A2)
        fci_A2 = sort(real.(eigvals(Hermitian(H2))))
        @test length(expected_A2) == 15
        @test fci_A2 ≈ expected_A2 atol=1e-12

        # A = 3 checks (dim = C(6,3) = 20): half-integer total J in {1/2, 3/2, 5/2}
        basis3, H3 = build_fci_hamiltonian(orbitals, eps_shell, V_m, 3)
        @test length(basis3) == 20
        @test norm(H3 - H3') < 1e-12

        Jz3, Jp3, Jm3, Jsq3 = build_angular_momentum_operators(orbitals, 3)
        @test norm(H3 * Jz3 - Jz3 * H3) < 1e-12
        @test norm(H3 * Jsq3 - Jsq3 * H3) < 1e-12
        @test norm(H3 * Jp3 - Jp3 * H3) < 1e-12

        # Simultaneously diagonalize H3 + 1e-3 * Jsq3 to check exact (2J+1) multiplet structure
        # Better: inspect J^2 eigenvalues on H3 eigenspaces
        eig3 = eigen(Hermitian(H3))
        # Group eigenvalues within 1e-9 and verify total degeneracy and J^2 content
        used = falses(length(eig3.values))
        total_states_accounted = 0
        for i in eachindex(eig3.values)
            used[i] && continue
            grp = [k for k in eachindex(eig3.values) if abs(eig3.values[k] - eig3.values[i]) < 1e-9]
            for k in grp; used[k] = true; end
            Vsub = eig3.vectors[:, grp]
            j2_sub = real.(eigvals(Hermitian(Vsub' * Jsq3 * Vsub)))
            # With generic interaction parameters here, each eigenvalue has unique 2J+1 multiplet degeneracy
            if length(grp) == 2
                @test j2_sub ≈ fill(0.75, 2) atol=1e-11
            elseif length(grp) == 4
                @test j2_sub ≈ fill(3.75, 4) atol=1e-11
            elseif length(grp) == 6
                @test j2_sub ≈ fill(8.75, 6) atol=1e-11
            else
                @test all(x -> isapprox(x, 0.75; atol=1e-11) || isapprox(x, 3.75; atol=1e-11) || isapprox(x, 8.75; atol=1e-11), j2_sub)
            end
            total_states_accounted += length(grp)
        end
        @test total_states_accounted == 20
    end

    @testset "Gate 4b: Pandya particle-hole recoupling involution via Stage-3 6j" begin
        tja, tjb, tjc, tjd = 1, 3, 3, 1 # (1/2, 3/2, 3/2, 1/2)
        V_pp_table = Dict(2 => 0.73 - 0.19im, 4 => -1.12 + 0.31im)
        V_pp_fn(tJ) = get(V_pp_table, tJ, 0.0 + 0.0im)

        V_ph = Dict{Int,ComplexF64}()
        for tJp in max(abs(tja - tjb), abs(tjc - tjd)):2:min(tja + tjb, tjc + tjd)
            V_ph[tJp] = pandya_transform(tja, tjb, tjc, tjd, tJp, V_pp_fn)
        end

        # Applying Pandya back recovers V_pp(tJ) identically
        for tJ in max(abs(tja - tjd), abs(tjc - tjb)):2:min(tja + tjd, tjc + tjb)
            V_back = pandya_transform(tja, tjd, tjc, tjb, tJ, tJp -> get(V_ph, tJp, 0.0 + 0.0im))
            @test V_back ≈ V_pp_fn(tJ) atol=1e-13
        end
    end
end

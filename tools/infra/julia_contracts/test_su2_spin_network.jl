# test_su2_spin_network.jl
# Independent verification of SU2SpinNetwork.jl:
# analytic 3j/6j values, explicit 4-vertex/6-edge tetrahedral tensor contraction vs Racah 6j,
# direct 3-spin basis-change overlap matrices, 6j orthogonality, Biedenharn-Elliott pentagon,
# and SU(2) invariance of 3j intertwiners under arbitrary Euler rotations.

using Test
using LinearAlgebra

include("SU2SpinNetwork.jl")
using .SU2SpinNetwork

@testset "Stage 3: SU(2) Spin-Network Prototype & Recoupling Verification" begin
    @testset "Analytic Clebsch-Gordan, 3j, and 6j spot values" begin
        # Spin 1/2 ⊗ 1/2 -> J=1,0 (twice_j = 1,1 -> 2,0)
        @test clebsch_gordan(1, 1, 1, 1, 2, 2) ≈ 1.0
        @test clebsch_gordan(1, 1, 1, -1, 2, 0) ≈ inv(sqrt(2.0))
        @test clebsch_gordan(1, 1, 1, -1, 0, 0) ≈ inv(sqrt(2.0))
        @test clebsch_gordan(1, -1, 1, 1, 0, 0) ≈ -inv(sqrt(2.0))

        @test wigner3j(1, 1, 1, -1, 0, 0) ≈ inv(sqrt(2.0))
        @test wigner3j(2, 2, 2, 0, 2, -2) ≈ -inv(sqrt(6.0))

        # Analytic 6j benchmarks
        @test wigner6j(1, 1, 0, 1, 1, 0) ≈ -0.5
        @test wigner6j(1, 1, 0, 1, 1, 2) ≈ 0.5
        @test wigner6j(1, 1, 2, 1, 1, 2) ≈ 1.0 / 6.0
        @test wigner6j(2, 2, 2, 2, 2, 2) ≈ 1.0 / 6.0
        @test wigner6j(2, 2, 4, 2, 2, 4) ≈ 1.0 / 30.0
    end

    @testset "Tetrahedral 4-vertex/6-edge spin-network contraction == Racah 6j" begin
        cases = [
            (1, 1, 0, 1, 1, 0),
            (1, 1, 0, 1, 1, 2),
            (1, 1, 2, 1, 1, 2),
            (2, 1, 1, 2, 1, 1),
            (2, 2, 2, 2, 2, 2),
            (3, 2, 1, 2, 3, 2),
            (3, 3, 2, 3, 3, 4),
            (3, 3, 4, 3, 3, 4),
            (4, 3, 3, 2, 3, 3),
        ]
        for tup in cases
            net = contract_tetrahedron_network(tup...)
            racah = wigner6j(tup...)
            @test net ≈ racah atol=1e-13
        end
    end

    @testset "Direct 3-spin Hilbert-space recoupling matrix matches 6j formula" begin
        for (tj1, tj2, tj3) in [(1, 1, 1), (1, 2, 1), (2, 2, 2), (3, 1, 2), (3, 3, 3)]
            for tJ in abs(abs(tj1 - tj2) - tj3):2:(tj1 + tj2 + tj3)
                triangle_ok(tj1, tj2, tJ) || true
                j12s, j23s, U = recoupling_matrix_direct(tj1, tj2, tj3, tJ)
                isempty(j12s) && continue
                # Direct recoupling matrix must be orthogonal
                @test U' * U ≈ Matrix{Float64}(I, length(j23s), length(j23s)) atol=1e-12
                @test U * U' ≈ Matrix{Float64}(I, length(j12s), length(j12s)) atol=1e-12
                for (a, tj12) in enumerate(j12s), (b, tj23) in enumerate(j23s)
                    ph = div(tj1 + tj2 + tj3 + tJ, 2)
                    sgn = iseven(ph) ? 1.0 : -1.0
                    predicted = sgn * sqrt(Float64((tj12 + 1) * (tj23 + 1))) *
                                contract_tetrahedron_network(tj1, tj2, tj12, tj3, tJ, tj23)
                    @test U[a, b] ≈ predicted atol=1e-12
                end
            end
        end
    end

    @testset "6j orthogonality & Biedenharn-Elliott pentagon identity" begin
        # Orthogonality: sum_{j3} (2j3+1)(2j6+1) {j1 j2 j3; j4 j5 j6}{j1 j2 j3; j4 j5 j6'} = delta_{j6, j6'}
        tj1, tj2, tj4, tj5 = 3, 2, 3, 4
        j6_vals = [x for x in max(abs(tj1 - tj5), abs(tj4 - tj2)):2:min(tj1 + tj5, tj4 + tj2)]
        for tj6 in j6_vals, tj6p in j6_vals
            s = sum(
                Float64((tj3 + 1) * (tj6 + 1)) *
                wigner6j(tj1, tj2, tj3, tj4, tj5, tj6) *
                wigner6j(tj1, tj2, tj3, tj4, tj5, tj6p)
                for tj3 in max(abs(tj1 - tj2), abs(tj4 - tj5)):2:min(tj1 + tj2, tj4 + tj5)
            )
            @test s ≈ (tj6 == tj6p ? 1.0 : 0.0) atol=1e-13
        end

        # Biedenharn-Elliott identity
        # sum_x (-1)^(a+b+c+d+e+f+p+q+r+x) (2x+1) {a b x; c d p}{c d x; e f q}{e f x; b a r}
        #   = {p q r; e a d}{p q r; f b c}
        a, b, c, d, e, f = 1, 2, 3, 2, 1, 2
        p, q, r = 2, 2, 2
        rhs = wigner6j(p, q, r, e, a, d) * wigner6j(p, q, r, f, b, c)
        xmin = max(abs(a - b), abs(c - d), abs(e - f))
        xmax = min(a + b, c + d, e + f)
        lhs = 0.0
        for x in xmin:2:xmax
            S = div(a + b + c + d + e + f + p + q + r + x, 2)
            sgn = iseven(S) ? 1.0 : -1.0
            lhs += sgn * Float64(x + 1) *
                   wigner6j(a, b, x, c, d, p) *
                   wigner6j(c, d, x, e, f, q) *
                   wigner6j(e, f, x, b, a, r)
        end
        @test lhs ≈ rhs atol=1e-13
    end

    @testset "SU(2) intertwiner invariance of Wigner 3j tensors" begin
        for (tj1, tj2, tj3) in [(1, 1, 2), (2, 2, 2), (3, 2, 1), (3, 3, 4)]
            # Generators satisfy [Jx, Jy] = i Jz and J^2 = j(j+1) I
            Jx, Jy, Jz = su2_generators(tj1)
            j1 = tj1 / 2.0
            @test Jx * Jy - Jy * Jx ≈ 1.0im .* Jz atol=1e-13
            @test Jx * Jx + Jy * Jy + Jz * Jz ≈ (j1 * (j1 + 1)) .* Matrix{ComplexF64}(I, tj1 + 1, tj1 + 1) atol=1e-13

            m1s, m2s, m3s = m_values(tj1), m_values(tj2), m_values(tj3)
            T = zeros(ComplexF64, length(m1s), length(m2s), length(m3s))
            for (i1, tm1) in enumerate(m1s), (i2, tm2) in enumerate(m2s), (i3, tm3) in enumerate(m3s)
                T[i1, i2, i3] = wigner3j(tj1, tm1, tj2, tm2, tj3, tm3)
            end

            D1 = su2_rep_matrix_angles(tj1, 0.43, 1.17, -0.82)
            D2 = su2_rep_matrix_angles(tj2, 0.43, 1.17, -0.82)
            D3 = su2_rep_matrix_angles(tj3, 0.43, 1.17, -0.82)

            T_rot = zeros(ComplexF64, size(T)...)
            for i1 in eachindex(m1s), i2 in eachindex(m2s), i3 in eachindex(m3s)
                val = 0.0im
                for j1p in eachindex(m1s), j2p in eachindex(m2s), j3p in eachindex(m3s)
                    val += D1[i1, j1p] * D2[i2, j2p] * D3[i3, j3p] * T[j1p, j2p, j3p]
                end
                T_rot[i1, i2, i3] = val
            end
            @test norm(T_rot - T) < 1e-13
        end
    end
end

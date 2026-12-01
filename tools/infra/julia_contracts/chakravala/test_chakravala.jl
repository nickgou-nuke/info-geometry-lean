using Test
using Grassmann
using DirectSum

include("ChakravalaGA.jl")
using .ChakravalaGA

@testset "ChakravalaGA finite Clifford adapter" begin
    @testset "signature-dependent geometric product is not the wedge" begin
        @basis S"-++"
        @test blade_mul(v1, v1) ≈ -1
        @test blade_mul(v2, v2) ≈ 1
        @test wedge_mul(v1, v1) == 0
        @test blade_mul(v1, v2) ≈ v12
        @test blade_mul(v2, v1) ≈ -v12
    end

    @testset "finite Cl(5,5) prototype" begin
        @basis S"+-+-+-+-+-"
        @test blade_mul(v1, v1) ≈ 1
        @test blade_mul(v2, v2) ≈ -1
        @test blade_mul(v1, v2) + blade_mul(v2, v1) ≈ 0
        @test blade_mul(v3, v3) ≈ 1
        @test blade_mul(v10, v10) ≈ -1
    end

    @testset "finite Cl(3,3) prototype" begin
        @basis S"+++---"
        @test blade_mul(v1, v1) ≈ 1
        @test blade_mul(v3, v3) ≈ 1
        @test blade_mul(v4, v4) ≈ -1
        @test blade_mul(v6, v6) ≈ -1
        @test blade_mul(v2, v5) + blade_mul(v5, v2) ≈ 0
    end

    @testset "finite Cl(n+1,1) signatures" begin
        for n in 1:5
            signature = repeat("+", n + 1) * "-"
            V = Grassmann.Submanifold(DirectSum.Signature(signature))
            for i in 1:(n + 2)
                ei = Grassmann.getbasis(V, UInt64(1) << (i - 1))
                expected = i == n + 2 ? -1 : 1
                @test Grassmann.value(blade_mul(ei, ei)) == expected
            end
        end
    end

    @testset "normalized rotor sandwich is scale invariant" begin
        @basis S"+++"
        theta = 0.4
        rotor = exp(-(theta / 2) * v12)
        plain = v1 ⊘ rotor
        scaled = normalized_versor_sandwich(v1, 2 * rotor)
        normalized = normalized_versor_sandwich(v1, rotor)
        traditional = normalized_rotor_sandwich(rotor, v1)
        traditional_scaled = normalized_rotor_sandwich(2 * rotor, v1)
        @test normalized ≈ plain
        @test scaled ≈ plain
        @test traditional ≈ (rotor >>> v1)
        @test traditional_scaled ≈ traditional
        @test Grassmann.value(Grassmann.scalar(reverse(rotor) * rotor)) ≈ 1
        @test_throws DomainError normalized_versor_sandwich(v1, zero(rotor))
        @test_throws ArgumentError normalized_versor_sandwich(v1, 1 + v1)
        @test_throws ArgumentError normalized_rotor_sandwich(1 + v1, v1)
    end

    @testset "degenerate Cl(1,0,1) via DiagonalForm" begin
        # Signature("+0") silently drops '0' in DirectSum.jl; DiagonalForm(1, 0)
        # constructs the genuine degenerate metric e1^2 = 1, e2^2 = 0.
        V = Grassmann.Submanifold(DirectSum.DiagonalForm(1, 0))
        e1 = Grassmann.getbasis(V, UInt64(1))
        e2 = Grassmann.getbasis(V, UInt64(2))
        @test Grassmann.value(blade_mul(e1, e1)) == 1
        @test iszero(blade_mul(e2, e2))
        @test iszero(blade_mul(e1, e2) + blade_mul(e2, e1))
        @test wedge_mul(e1, e2) == blade_mul(e1, e2)
    end
end

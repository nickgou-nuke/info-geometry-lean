using Test
using LinearAlgebra

include("PositiveDefiniteHilbertMetric.jl")
using .PositiveDefiniteHilbertMetric

@testset "SPD-cone Hilbert projective distance" begin
    I₂ = Matrix{Float64}(I, 2, 2)
    A₂ = [2.0 0.0; 0.0 1.0]
    @test hilbert_distance(A₂, I₂) ≈ log(2.0)
    @test hilbert_distance(I₂, I₂) == 0.0

    # A and B do not commute, so this exercises the generalized-eigenvalue
    # congruence rather than a simultaneous diagonal or scalar reduction.
    θ = 0.37
    R = [cos(θ) -sin(θ); sin(θ) cos(θ)]
    A = [4.0 0.0; 0.0 1.0]
    B = R * [2.5 0.0; 0.0 0.8] * transpose(R)
    @test norm(A * B - B * A) > 1e-2

    dAB = hilbert_distance(A, B)
    dBA = hilbert_distance(B, A)
    @test dAB > 0
    @test dAB ≈ dBA atol=1e-12
    @test hilbert_distance(3.0 .* A, 0.25 .* B) ≈ dAB atol=1e-12

    C = [1.3 0.15; 0.15 2.2]
    @test dAB <= hilbert_distance(A, C) + hilbert_distance(C, B) + 1e-12

    @test_throws DimensionMismatch hilbert_distance(ones(2, 3), I₂)
    @test_throws ArgumentError hilbert_distance([1.0 1.0; 0.0 1.0], I₂)
    @test_throws PosDefException hilbert_distance([1.0 0.0; 0.0 -1.0], I₂)
end

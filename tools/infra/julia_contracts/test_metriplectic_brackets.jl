using Test
using LinearAlgebra

include("MetriplecticBrackets.jl")
using .MetriplecticBrackets

@testset "finite-dimensional metriplectic bracket laws" begin
    J = [0.0 1.0 0.0; -1.0 0.0 0.0; 0.0 0.0 0.0]
    G = [0.0 0.0 0.0; 0.0 1.0 0.0; 0.0 0.0 1.0]
    gradH = [1.0, 0.0, 0.0]
    gradS = [0.0, 0.0, 1.0]

    residuals = casimir_residuals(J, G, gradH, gradS)
    @test residuals.poisson_entropy == 0.0
    @test residuals.metric_energy == 0.0

    result = rates(J, G, gradH, gradS)
    @test isapprox(result.energy, 0.0; atol=1e-14)
    @test isapprox(result.poisson_entropy, 0.0; atol=1e-14)
    @test isapprox(result.metric_entropy, 1.0; atol=1e-14)
    @test isapprox(result.entropy, result.metric_entropy; atol=1e-14)

    @test bracket(J, gradH, gradS) == 0.0
    @test bracket(G, gradS, gradS) == 1.0
    @test_throws ArgumentError rates(J, [-1.0 0.0 0.0; 0.0 1.0 0.0; 0.0 0.0 1.0], gradH, gradS)
    @test_throws ArgumentError rates(J, G + [0.0 1.0 0.0; 0.0 0.0 0.0; 0.0 0.0 0.0], gradH, gradS)
end

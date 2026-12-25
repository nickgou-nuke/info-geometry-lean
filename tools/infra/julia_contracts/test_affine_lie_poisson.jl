# SPDX-License-Identifier: Apache-2.0
using LinearAlgebra
using Random
using Test

include("AffineLiePoisson.jl")
using .AffineLiePoisson

@testset "Affine Lie–Poisson coefficient identity" begin
    rng = MersenneTwister(0xC0AD)

    # A non-abelian 3D bracket tensor with the cyclic structure constants.
    C = zeros(Float64, 3, 3, 3)
    C[1, 2, 3] = C[2, 3, 1] = C[3, 1, 2] = 1.0
    C[2, 1, 3] = C[3, 2, 1] = C[1, 3, 2] = -1.0
    mu = randn(rng, 3)
    beta = randn(rng, 3)
    y = randn(rng, 3)
    theta = zeros(Float64, 3, 3)

    d = affine_casimir_defect(mu, C, theta, beta)
    bracket_value = affine_lie_poisson_bracket(mu, C, theta, beta, y)
    @test isapprox(bracket_value, dot(d, y); atol=1e-13)
    @test isapprox(d, -affine_coadjoint_action(mu, C, beta); atol=1e-13)

    # On an abelian coefficient algebra every alternating 2-form is a cocycle;
    # this example checks the affine fixed-point equation with a nonzero form.
    C0 = zeros(Float64, 3, 3, 3)
    theta0 = [0.0 0.0 0.0; 0.0 0.0 1.0; 0.0 -1.0 0.0]
    mu0 = randn(rng, 3)
    beta0 = [1.0, 0.0, 0.0]
    @test norm(affine_casimir_defect(mu0, C0, theta0, beta0)) == 0.0
    @test affine_lie_poisson_bracket(mu0, C0, theta0, beta0, y) == 0.0

    beta1 = [0.0, 1.0, 0.0]
    d1 = affine_casimir_defect(mu0, C0, theta0, beta1)
    @test isapprox(d1, transpose(theta0) * beta1; atol=1e-14)
    @test isapprox(affine_lie_poisson_bracket(mu0, C0, theta0, beta1, y), dot(d1, y); atol=1e-14)

    @test_throws DimensionMismatch affine_casimir_defect(mu, C, theta, zeros(2))
end

# SPDX-License-Identifier: Apache-2.0
using LinearAlgebra
using Random
using Test

include("ActionAngleHessianMetric.jl")
using .ActionAngleHessianMetric

@testset "Action-angle Hessian metric" begin
    rng = MersenneTwister(0xA771)
    A = randn(rng, 5, 5)
    G = transpose(A) * A + Matrix{Float64}(I, 5, 5)
    K = action_angle_metric_matrix(G)
    @test isapprox(K, transpose(K); rtol=1e-12, atol=1e-12)

    x, θ, y, φ = (randn(rng, 5) for _ in 1:4)
    direct = action_angle_form(G, x, θ, y, φ)
    packed = dot(vcat(x, θ), K * vcat(y, φ))
    @test isapprox(direct, packed; rtol=1e-12, atol=1e-12)

    for _ in 1:100
        a, b = randn(rng, 5), randn(rng, 5)
        if any(!iszero, a) || any(!iszero, b)
            @test action_angle_form(G, a, b, a, b) > 0
        end
    end

    @test_throws DimensionMismatch action_angle_form(G, zeros(4), zeros(5), zeros(5), zeros(5))
    @test_throws ArgumentError action_angle_metric_matrix([1.0 2.0; 0.0 1.0])
    @test_throws PosDefException action_angle_metric_matrix([1.0 0.0; 0.0 -1.0])
end

@testset "Exact homogeneous polynomial Hessian potential" begin
    R = Rational{BigInt}
    P = ActionAngleHessianMetric.ExactPolynomial
    poly(terms...) = P(Dict{Tuple{Vararg{Int}},R}(terms))
    zero_poly = P()

    # Hessian of x^4 + 2x^2y^2 + 3y^4, represented without floating point.
    G = Matrix{P}(undef, 2, 2)
    G[1, 1] = poly((2, 0) => big(12)//big(1), (0, 2) => big(4)//big(1))
    G[1, 2] = poly((1, 1) => big(8)//big(1))
    G[2, 1] = poly((1, 1) => big(8)//big(1))
    G[2, 2] = poly((2, 0) => big(4)//big(1), (0, 2) => big(36)//big(1))
    @test zero_poly == P()

    u = polynomial_hessian_potential(G, 2)
    @test all(sum(exponent) == 4 for exponent in keys(u))
    recovered = [polynomial_derivative(polynomial_derivative(u, j), i)
                 for i in 1:2, j in 1:2]
    @test recovered == G

    # The first integration stage also works directly on a closed homogeneous form.
    F = [poly((2, 1) => big(3)//big(1), (0, 3) => big(5)//big(1)),
         poly((3, 0) => big(1)//big(1), (1, 2) => big(15)//big(1))]
    primitive = homogeneous_closed_one_form_primitive(F, 3)
    @test polynomial_derivative(primitive, 1) == F[1]
    @test polynomial_derivative(primitive, 2) == F[2]

    nonsymmetric = copy(G)
    nonsymmetric[1, 2] = zero_poly
    @test_throws ArgumentError polynomial_hessian_potential(nonsymmetric, 2)

    nonhomogeneous = copy(G)
    nonhomogeneous[1, 1] = poly((0, 0) => big(1)//big(1))
    @test_throws ArgumentError polynomial_hessian_potential(nonhomogeneous, 2)

    nonclosed = fill(zero_poly, 2, 2)
    nonclosed[1, 1] = poly((1, 1) => big(1)//big(1))
    @test_throws ArgumentError polynomial_hessian_potential(nonclosed, 2)
end

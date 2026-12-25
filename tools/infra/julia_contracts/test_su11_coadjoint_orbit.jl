# SPDX-License-Identifier: Apache-2.0
using LinearAlgebra
using Random
using Test

include("SU11CoadjointOrbit.jl")
using .SU11CoadjointOrbit

@testset "Two-by-two quadratic family and disk moment map" begin
    rng = MersenneTwister(0x5A11)
    for _ in 1:100
        r = 0.2 + 2rand(rng)
        η = randn(rng) + im * randn(rng)
        B = su11_generator(r, η)
        c = quadratic_parameter(r, η)
        @test B * B ≈ c * I(2) atol=1e-12 rtol=1e-12
        kind = quadratic_type(r, η)
        @test kind == (c < 0 ? :elliptic : c > 0 ? :hyperbolic : :parabolic)
    end

    for _ in 1:100
        θ = 2π * rand(rng)
        rad = sqrt(rand(rng)) * 0.999
        z = rad * cis(θ)
        ρ = 0.5 + rand(rng)
        @test abs(hyperboloid_residual(ρ, z)) < 2e-11
        J1, J2, J3 = moment_coordinates(ρ, z)
        @test J1 > 0
        @test J1 ≥ ρ
        U1 = ComplexF64[1 0; 0 -1]
        U2 = ComplexF64[0 im; im 0]
        U3 = ComplexF64[0 1; -1 0]
        @test J1 * U1 + J2 * U2 + J3 * U3 ≈ moment_map_matrix(ρ, z) atol=2e-12
        d = 1 - abs2(z)
        lorentz_order = [2ρ * real(z) / d, 2ρ * imag(z) / d, ρ * (1 + abs2(z)) / d]
        @test lorentz_order ≈ [-J3, J2, J1] atol=2e-12
    end

    # A nontrivial null element gives the square-zero polynomial flow.
    B0 = su11_generator(1.0, 1.0 + 0im)
    @test !iszero(B0)
    @test iszero(B0 * B0)
    S = parabolic_flow(0.37, B0)
    T = parabolic_flow(-0.11, B0)
    @test S * T ≈ parabolic_flow(0.26, B0) atol=1e-14
    @test_throws DomainError moment_coordinates(1.0, 1.0 + 0im)
    @test iszero(su11_generator(0.0, 0.0 + 0im))
    @test elliptic_component(2.0, 1.0 + 1im)
    @test !elliptic_component(1.0, 2.0 + 0im)
end

@testset "Truncated radial partition formula" begin
    for (ρ, t, R) in ((0.75, 0.6, 0.4), (1.25, 1.1, 0.7), (2.0, 0.35, 0.9))
        closed = radial_partition_closed_form(ρ, t, R)
        numeric = radial_partition_simpson(ρ, t, R; n=4096)
        @test isapprox(numeric, closed; atol=2e-10, rtol=2e-10)
        @test radial_partition_integrand(ρ, t, 0.0) == 0.0
    end

    ρ, t = 1.3, 0.8
    full_limit = 2π * exp(-t * ρ) / t
    @test abs(radial_partition_closed_form(ρ, t, 0.99) - full_limit) <
          abs(radial_partition_closed_form(ρ, t, 0.9) - full_limit)
    @test_throws DomainError radial_partition_closed_form(ρ, 0.0, 0.5)
    @test_throws DomainError radial_partition_integrand(ρ, t, 1.0)
    @test_throws ArgumentError radial_partition_simpson(ρ, t, 0.5; n=3)
end

# SPDX-License-Identifier: Apache-2.0
using LinearAlgebra
using Random
using Test

include("PositiveMatrixDikin.jl")
using .PositiveMatrixDikin

@testset "Full-matrix Dikin trace geometry" begin
    rng = MersenneTwister(0xD1A1)
    A = randn(rng, ComplexF64, 4, 4)
    P = A' * A + Matrix{ComplexF64}(I, 4, 4)
    C = randn(rng, ComplexF64, 4, 4)
    H0 = (C + C') / 2
    q0 = dikin_trace_quadratic(P, H0)
    H = H0 / (4sqrt(q0))

    @test norm(P * H - H * P) > 1e-6
    report = dikin_unit_step_report(P, H)
    @test report.squared_radius ≈ dikin_trace_quadratic(P, H)
    @test report.squared_radius ≈ real(tr((P \ H) * (P \ H))) atol=1e-10
    @test report.inside_unit_ellipsoid
    @test report.positive_definite_step
    @test report.lower_normalized_margin >= -1e-10
    @test report.upper_normalized_margin >= -1e-10

    directional = neg_logdet_directional_report(P, H)
    @test directional.second_derivative ≈ report.squared_radius atol=1e-10
    @test directional.third_derivative ≈ -2directional.cubic_form atol=1e-10
    @test directional.third_bound_slack >= -1e-10
    @test directional.gradient_bound_slack >= -1e-10
    @test directional.dimension == size(P, 1)

    Qraw = randn(rng, ComplexF64, 4, 4)
    Q = Matrix(qr(Qraw).Q)
    @test dikin_trace_quadratic(Q' * P * Q, Q' * H * Q) ≈
          report.squared_radius atol=1e-10
    @test dikin_trace_quadratic(P, 2H) ≈ 4report.squared_radius atol=1e-10

    # A non-unitary, generally noncommuting congruence exercises the full
    # determinant cocycle and Hessian invariance, not only unitary invariance.
    G = randn(rng, ComplexF64, 4, 4) + 3Matrix{ComplexF64}(I, 4, 4)
    congruence = neg_logdet_congruence_report(P, H, G)
    @test congruence.potential_after ≈ congruence.expected_potential_after atol=1e-10
    @test congruence.hessian_after ≈ congruence.hessian_before atol=1e-10
    @test abs(congruence.potential_shift_residual) < 1e-10
    @test abs(congruence.hessian_residual) < 1e-10
    @test congruence.third_directional_after ≈
          congruence.third_directional_before atol=1e-9
    @test abs(congruence.third_directional_residual) < 1e-9

    outside = dikin_unit_step_report(P, 5H)
    @test !outside.inside_unit_ellipsoid

    @test_throws ArgumentError dikin_trace_quadratic(P, Matrix{ComplexF64}(I, 4, 4) * im)
    @test_throws PosDefException dikin_trace_quadratic(-P, H)
    @test_throws DimensionMismatch dikin_trace_quadratic(P, zeros(ComplexF64, 3, 3))
end

# SPDX-License-Identifier: Apache-2.0
using LinearAlgebra
using Test

include("SiegelLogDetPotential.jl")
using .SiegelLogDetPotential

@testset "Finite Siegel log-determinant potential" begin
    X = [0.2 0.4; 0.4 -0.1]
    Y = [1.5 0.2; 0.2 0.9]
    Z = complex.(X, Y)

    # A lower symplectic shear with a non-scalar C block. The input Z and C
    # do not commute, exercising the ordered matrix fractional-linear action.
    A = Matrix{Float64}(I, 2, 2)
    B = zeros(2, 2)
    C = [0.7 0.0; 0.0 0.1]
    D = Matrix{Float64}(I, 2, 2)
    S = [A B; C D]

    @test norm(C * Z - Z * C) > 1e-6
    report = siegel_logdet_potential_report(S, Z)
    @test report.symplectic_residual < 1e-12
    @test report.imaginary_part_congruence_residual < 1e-12
    @test abs(report.potential_shift_residual) < 1e-12
    @test isposdef(Hermitian(op_imaginary_part(report.transformed_point)))

    # Compose an upper and lower symplectic shear and compare sequential and
    # product actions, including the additive logarithmic determinant shift.
    Q = [0.2 0.3; 0.3 0.1]
    S2 = [A Q; zeros(2, 2) D]
    cocycle = siegel_logdet_shift_cocycle_report(S, S2, Z)
    @test cocycle.action_residual < 1e-12
    @test abs(cocycle.cocycle_residual) < 1e-12
    @test abs(cocycle.determinant_cocycle_residual) < 1e-12

    @test_throws ArgumentError siegel_logdet_potential_report(2S, Z)
    nonsymmetric_Z = Z + ComplexF64[0 0.2im; 0 0]
    @test_throws ArgumentError siegel_logdet_potential_report(S, nonsymmetric_Z)
    @test_throws DimensionMismatch siegel_logdet_potential_report(zeros(2, 2), Z)
end

@testset "Matrix-valued Sp₂ log-volume cocycle" begin
    # The lower shear has genuinely matrix-valued coefficient C. It is
    # Hermitian, so A=D=I, B=0, C=C* satisfies all six Sp₂ star-relations.
    A = Matrix{ComplexF64}(I, 2, 2)
    B = zeros(ComplexF64, 2, 2)
    C = ComplexF64[0.7 0.2im; -0.2im 0.15]
    D = Matrix{ComplexF64}(I, 2, 2)
    X = ComplexF64[0.2 0.4; 0.4 -0.1]
    Y = ComplexF64[1.5 0.2; 0.2 0.9]
    Z = X + im * Y

    report = operator_sp2_logvolume_report(A, B, C, D, Z)
    @test maximum(values(report.group_residuals)) < 1e-12
    @test report.coefficient_noncommutation > 1e-6
    @test report.imaginary_part_congruence_residual < 1e-12
    @test abs(report.potential_shift_residual) < 1e-12
    @test isposdef(Hermitian(op_imaginary_part(report.transformed_point)))

    # Compose an upper shear with a lower shear. Both have genuinely
    # matrix-valued Hermitian coefficients, and the block products retain
    # their noncommutative order.
    A1 = Matrix{ComplexF64}(I, 2, 2)
    B1 = ComplexF64[0.25 0.1im; -0.1im 0.08]
    C1 = zeros(ComplexF64, 2, 2)
    D1 = Matrix{ComplexF64}(I, 2, 2)
    A2 = Matrix{ComplexF64}(I, 2, 2)
    B2 = zeros(ComplexF64, 2, 2)
    C2 = C
    D2 = Matrix{ComplexF64}(I, 2, 2)
    @test norm(B1 * Z - Z * B1) > 1e-6

    cocycle = operator_sp2_logvolume_cocycle_report(
        A1, B1, C1, D1, A2, B2, C2, D2, Z)
    @test cocycle.second_action.coefficient_noncommutation > 1e-6
    @test abs(cocycle.potential_cocycle_residual) < 1e-12
    @test abs(cocycle.determinant_cocycle_residual) < 1e-12
    @test cocycle.action_residual < 1e-12
    @test cocycle.automorphy_factor_residual < 1e-12
end

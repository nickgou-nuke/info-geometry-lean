using Test
using LinearAlgebra
include("QuasiModularDrazin.jl")
using .QuasiModularDrazin

const Q = Rational{BigInt}
q(n::Integer,d::Integer=1) = BigInt(n)//BigInt(d)

@testset "Ramanujan derivation Lie relations" begin
    p = 3*e2^4*e4^2 - 2*e2*e4*e6 + 7*e6^2 + 5*e4^3
    residuals = sl2_residuals(p)
    @test iszero(residuals.weight_ramanujan)
    @test iszero(residuals.weight_anomaly)
    @test iszero(residuals.anomaly_ramanujan)
    for g in (e2,e4,e6)
        @test all(iszero, values(sl2_residuals(g).weight_ramanujan.terms))
    end
end

@testset "Serre anomaly cancellation" begin
    for a in 0:4, b in 0:4
        p = e4^a * e6^b
        k = 4a + 6b
        @test iszero(serre_anomaly_residual(k,p))
        @test iszero(serre_weight_residual(k,p))
    end
end

@testset "Multivariate polynomial Taylor expansion in dual numbers" begin
    p = 3*e2^4*e4^2 - 2*e2*e4*e6 + 7*e6^2 + 5*e4^3 + 11*e2
    x = (q(2,3), q(-1,2), q(3,5))
    dx = (q(4,7), q(2,9), q(-5,6))
    report = polynomial_dual_taylor_report(p, x, dx)
    @test report.exact_identity
    @test iszero(report.value_residual)
    @test iszero(report.directional_residual)
    @test dual_evaluate(p, x, dx) ==
        DualTangent(evaluate(p, x), directional_derivative(p, x, dx))
end

@testset "Ramanujan derivation as an exact polynomial vector field" begin
    p = 3*e2^4*e4^2 - 2*e2*e4*e6 + 7*e6^2 + 5*e4^3 + 11*e2
    x = (q(2,3), q(-1,2), q(3,5))
    field = ramanujan_vector_field(x)
    expected = (
        (x[1]^2 - x[2])/12,
        (x[1]*x[2] - x[3])/3,
        (x[1]*x[3] - x[2]^2)/2,
    )
    @test field == expected
    report = ramanujan_vector_field_report(p, x)
    @test report.exact_identity
    @test iszero(report.derivation_residual)
    @test iszero(report.dual_tangent_residual)
end

@testset "Dual-number Möbius derivative" begin
    a,b,c,d,z = q(1),q(1),q(1),q(2),q(2)
    γz = dual_mobius(a,b,c,d,z)
    @test γz.value == q(3,4)
    @test γz.tangent == q(1,16)

    k, f, fp = 4, q(2), q(3)
    A = c*z+d
    fγp = derivative_anomaly(k,a,b,c,d,z,f,fp)
    lhs = DualTangent(A^k*f,fγp/A^2)
    rhs = DualTangent(A,c)^k * DualTangent(f,fp)
    @test lhs == rhs
end

@testset "Noncommutative inverse remainder" begin
    report = noncommutative_inverse_report()
    @test report.square_zero_residual == 0
    @test report.truncated_inverse_residual > 0.1
    @test report.exact_remainder_residual < 1e-12
end

@testset "Commuting square-zero Möbius tangent in a matrix algebra" begin
    # Two spectral blocks, each carrying a nonzero square-zero direction that
    # commutes with its base block. This instantiates the generic associative
    # algebra identity without reducing the matrix carrier to scalars.
    Z = Q[q(2) q(0) q(0) q(0);
          q(0) q(2) q(0) q(0);
          q(0) q(0) q(3) q(0);
          q(0) q(0) q(0) q(3)]
    N = Q[q(0) q(1) q(0) q(0);
          q(0) q(0) q(0) q(0);
          q(0) q(0) q(0) q(2);
          q(0) q(0) q(0) q(0)]
    report = commuting_square_zero_mobius_report(Z, N, q(1), q(1), q(1), q(2))
    @test all(iszero, values(report))
end

@testset "Canonical Drazin radical resolvent truncation" begin
    # One invertible core mode and one size-two nilpotent Jordan chain.
    M = Q[q(2) q(0) q(0); q(0) q(0) q(1); q(0) q(0) q(0)]
    M_D = Q[q(1,2) q(0) q(0); q(0) q(0) q(0); q(0) q(0) q(0)]
    report = drazin_radical_resolvent_report(M, M_D, q(1), q(3))
    @test all(iszero, values(report))
end

@testset "Drazin radical Möbius tangent identity" begin
    # The same active scalar core and square-zero Jordan radical, with an
    # SL₂ coefficient tuple (a,b,c,d) = (1,1,1,2).
    M = Q[q(2) q(0) q(0); q(0) q(0) q(1); q(0) q(0) q(0)]
    M_D = Q[q(1,2) q(0) q(0); q(0) q(0) q(0); q(0) q(0) q(0)]
    report = drazin_radical_mobius_report(M, M_D, q(1), q(1), q(1), q(2))
    @test all(iszero, values(report))
    @test_throws ArgumentError drazin_radical_mobius_report(M, M_D, q(1), q(1), q(1), q(3))
end

@testset "Noncommutative coefficient Drazin Möbius remainder" begin
    # The canonical split has a one-dimensional invertible core and a
    # square-zero radical. The coefficient c = E₃₂ does not commute with N;
    # consequently K = cN = E₃₃ is not square-zero and the correction term is
    # nonzero even though N² = 0.
    M = Q[q(2) q(0) q(0); q(0) q(0) q(1); q(0) q(0) q(0)]
    M_D = Q[q(1,2) q(0) q(0); q(0) q(0) q(0); q(0) q(0) q(0)]
    Id = Matrix{Q}(I, 3, 3)
    a = copy(Id)
    a[1,2] = q(1)
    b = zeros(Q, 3, 3)
    b[1,3] = q(1)
    c = zeros(Q, 3, 3)
    c[3,2] = q(1)
    d = copy(Id)
    report = drazin_operator_mobius_remainder_report(M, M_D, a, b, c, d)
    @test iszero(report.drazin_comm)
    @test iszero(report.drazin_reflexive)
    @test iszero(report.drazin_index2)
    @test iszero(report.radical_square)
    @test iszero(report.core_denominator_inverse)
    @test iszero(report.full_denominator_inverse)
    @test report.quadratic_remainder == q(1,2)
    @test iszero(report.operator_mobius_remainder_identity)
end

@testset "Noncommutative polynomial finite difference" begin
    # X = E₂₁ and N = E₁₂ satisfy N² = 0 but N*X*N = N. For p(t)=t³
    # the exact difference therefore contains a nonzero term omitted by p'(X)N.
    X = Q[q(0) q(0); q(1) q(0)]
    N = Q[q(0) q(1); q(0) q(0)]
    report = noncommutative_polynomial_difference_report(Q[q(0), q(0), q(0), q(1)], X, N)
    @test iszero(report.increment_square)
    @test iszero(report.exact_divided_difference)
    @test report.ordered_first_variation > 0
    @test report.separated_two_increment_words > 0
    @test report.naive_first_order_difference == q(1)
    empty_report = noncommutative_polynomial_difference_report(Q[], X, N)
    @test iszero(empty_report.exact_divided_difference)
    @test iszero(empty_report.ordered_first_variation)
    @test iszero(empty_report.naive_first_order_difference)

    # This pair does not commute, but every two-increment word vanishes. The
    # ordered first variation is therefore exact although p'(X)N is not.
    X2 = Q[q(1) q(0); q(0) q(0)]
    N2 = Q[q(0) q(1); q(0) q(0)]
    report2 = noncommutative_polynomial_difference_report(Q[q(0), q(0), q(0), q(1)], X2, N2)
    @test iszero(report2.separated_two_increment_words)
    @test iszero(report2.ordered_first_variation)
    @test report2.base_increment_commutator == q(1)
    @test report2.naive_first_order_difference > 0
end

@testset "Twisted bimodule Hochschild cocycle" begin
    # The weighted commutator is a cocycle for the conjugated bimodule actions.
    # The final field records that it need not be an ordinary derivation.
    u = Q[q(1) q(1); q(0) q(1)]
    v = Q[q(1) q(0); q(1) q(1)]
    N = Q[q(0) q(1); q(0) q(0)]
    x = Q[q(0) q(0); q(1) q(0)]
    y = Q[q(1) q(0); q(0) q(0)]
    m = Q[q(1) q(1); q(0) q(1)]
    report = twisted_inner_cocycle_report(u, v, N, x, y, m)
    @test iszero(report.left_action_product)
    @test iszero(report.right_action_product)
    @test iszero(report.left_right_commutation)
    @test iszero(report.twisted_hochschild_d1)
    @test !iszero(report.ordinary_hochschild_d1)
    @test_throws DimensionMismatch twisted_inner_cocycle_report(u, v, N, x, y, zeros(Q, 3, 3))
end

@testset "Drazin core-resolvent twisted cocycle" begin
    M = Q[q(2) q(0) q(0); q(0) q(0) q(1); q(0) q(0) q(0)]
    M_D = Q[q(1,2) q(0) q(0); q(0) q(0) q(0); q(0) q(0) q(0)]
    x = Q[q(0) q(1) q(0); q(0) q(0) q(1); q(1) q(0) q(0)]
    y = Q[q(1) q(0) q(1); q(0) q(1) q(0); q(0) q(1) q(1)]
    m = Q[q(1) q(1) q(0); q(0) q(1) q(1); q(1) q(0) q(1)]
    report = drazin_resolvent_twisted_cocycle_report(M, M_D, q(1), q(1), x, y, m)
    @test all(iszero, (report.drazin_comm, report.drazin_reflexive,
        report.drazin_index2, report.radical_square,
        report.core_denominator_inverse_left, report.core_denominator_inverse_right,
        report.left_action_product, report.right_action_product,
        report.left_right_commutation, report.twisted_hochschild_d1))
    @test !iszero(report.ordinary_hochschild_d1)
    @test_throws ArgumentError drazin_resolvent_twisted_cocycle_report(
        M, M_D, q(0), q(1), x, y, m)
end

@testset "Noncommutative bimodule covariance composition" begin
    # Successive left factors retain their order; star reverses the right
    # factor order. These invertible unipotent matrices do not commute, so
    # collapsing their powers to the power of the product gives a false law.
    u1 = Q[q(1) q(1) q(0);
           q(0) q(1) q(1);
           q(0) q(0) q(1)]
    u2 = Q[q(1) q(0) q(0);
           q(1) q(1) q(0);
           q(0) q(1) q(1)]
    F = Q[q(1) q(2) q(0);
          q(0) q(1) q(3);
          q(4) q(0) q(1)]
    report = bimodule_covariance_composition_report(u1, u2, F, 3, 2)
    @test iszero(report.sequential_order_residual)
    @test !iszero(report.noncommutativity_residual)
    @test !iszero(report.invalid_collapsed_power_residual)
end

@testset "Polynomial response on the Drazin radical" begin
    M = Q[q(2) q(0) q(0); q(0) q(0) q(1); q(0) q(0) q(0)]
    M_D = Q[q(1,2) q(0) q(0); q(0) q(0) q(0); q(0) q(0) q(0)]
    # p(x) = 2 + 3x + 4x² + 5x³, coefficient vector in ascending order.
    report = drazin_polynomial_tangent_report(M, M_D, Q[q(2), q(3), q(4), q(5)])
    @test all(iszero, values(report))
    @test all(iszero, values(drazin_polynomial_tangent_report(M, M_D, Q[])))
    # With zero linear coefficient, the radical contribution vanishes even
    # though higher-degree terms remain on the invertible core.
    no_linear_term = drazin_polynomial_tangent_report(M, M_D, Q[q(7), q(0), q(2)])
    @test iszero(no_linear_term.polynomial_first_coefficient_identity)
    @test iszero(no_linear_term.polynomial_tangent_identity)
end

@testset "Polynomial functional calculus after Drazin Möbius tangent" begin
    M = Q[q(2) q(0) q(0); q(0) q(0) q(1); q(0) q(0) q(0)]
    M_D = Q[q(1,2) q(0) q(0); q(0) q(0) q(0); q(0) q(0) q(0)]
    coefficients = Q[q(2), q(3), q(4), q(5)]
    report = drazin_mobius_polynomial_tangent_report(
        M, M_D, coefficients, q(1), q(1), q(1), q(2))
    @test all(iszero, values(report))
    @test_throws ArgumentError drazin_mobius_polynomial_tangent_report(
        M, M_D, coefficients, q(1), q(1), q(1), q(3))
end

@testset "Strict operator Siegel interior has zero Drazin radical" begin
    # A deterministic 16-dimensional dense operator sample. Its Hermitian
    # real and imaginary parts do not commute, so it exercises the nonnormal
    # operator domain without replacing it by a scalar or diagonal model.
    n = 16
    Araw = ComplexF64[
        (i == j ? i / 7 : 1 / (i + j)) +
        im * (i == j ? 0 : (i - j) / (i + j)^2)
        for i in 1:n, j in 1:n
    ]
    A = (Araw + adjoint(Araw)) / 2
    B = Diagonal(Float64.(1:n) ./ n)
    Z = A + im * B
    @test A * B != B * A
    report = siegel_interior_drazin_report(Z)
    @test report.imaginary_part_positive_definite
    @test report.minimum_cholesky_diagonal > 0
    @test report.inverse_left < 1e-10
    @test report.inverse_right < 1e-10
    @test report.core_projector_idempotent < 1e-10
    @test report.radical_projector < 1e-10
    @test report.drazin_radical < 1e-10
    @test_throws ArgumentError siegel_interior_drazin_report(ComplexF64[1 0; 0 1])
end

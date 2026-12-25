using Test
using LinearAlgebra

include("OzakiDrazinIteration.jl")
using .OzakiDrazinIteration

@testset "signed residues and exact CRT GEMM" begin
    @test signed_symmetric_center(128, 256) == -128
    @test signed_symmetric_center(-128, 256) == -128
    @test signed_symmetric_center(129, 256) == -127
    for x in -10_000:10_000
        r = signed_symmetric_center(x, 256)
        @test -128 <= r <= 127
        @test mod(r - x, 256) == 0
    end

    moduli = BigInt[256, 255, 253]
    A = BigInt[3 -7 2; 5 1 -4]
    B = BigInt[2 9; -3 1; 6 -8]
    @test ozaki_crt_gemm(A, B, moduli) == A * B
    @test garner_reconstruct(BigInt[mod(17, 256), mod(17, 255)], BigInt[256, 255]) == 17
    @test_throws ArgumentError ozaki_crt_gemm(A, B, BigInt[15, 21])
end

@testset "exact fixed-point quantization followed by CRT GEMM" begin
    A = Float64[0.1 -1.25; 2.0 0.75]
    B = Float64[-0.5 0.125; 1.5 -2.0]
    bits = 8
    moduli = BigInt[256, 255, 253, 251]
    got = ozaki_fixedpoint_gemm(A, B, moduli, bits)
    Aint = fixedpoint_integer_matrix(A, bits)
    Bint = fixedpoint_integer_matrix(B, bits)
    @test got.integer_product == Aint * Bint
    @test got.value == map(x -> x // (BigInt(1) << (2bits)), Aint * Bint)

    # Float64-to-rational conversion preserves the input binary values exactly.
    exact_product = map(Rational{BigInt}, A) * map(Rational{BigInt}, B)
    max_error = maximum(abs, exact_product - got.value)
    @test max_error <= got.error_bound
    @test got.input_scale == BigInt(1) << bits
    @test_throws DomainError fixedpoint_integer_matrix(A, -1)
    @test_throws ArgumentError fixedpoint_integer_matrix(reshape([Inf], 1, 1), bits)
    @test_throws DomainError ozaki_fixedpoint_gemm(A, B, BigInt[256], bits)
end

@testset "finite CRT-routed Cline Drazin iterate" begin
    A = BigInt[0 1 0; 0 0 0; 0 0 1]
    D = BigInt[0 0 0; 0 0 0; 0 0 1]
    G = copy(D)
    moduli = BigInt[256, 255, 253]

    @test A * D == D * A
    @test D * A^2 * D == D
    @test A^3 * D == A^2
    @test ozaki_newton_schulz_iter(A^5, G, 5, moduli) == G
    @test ozaki_cline_drazin_lift(A, G, 2, 5, moduli) == D
    large = reshape(BigInt[100_000], 1, 1)
    @test_throws DomainError ozaki_crt_gemm(large, large, BigInt[256])
end

@testset "two-product modular complex GEMM" begin
    Are = BigInt[2 -3; 5 1]
    Aim = BigInt[1 4; -2 3]
    Bre = BigInt[3 2; -1 4]
    Bim = BigInt[-2 1; 3 -1]
    moduli = BigInt[5, 13, 17]
    roots = BigInt[2, 5, 4] # squares are -1 in the corresponding residue rings

    got_re, got_im = ozaki_crt_gemm_2m(Are, Aim, Bre, Bim, moduli, roots)
    @test got_re == Are * Bre - Aim * Bim
    @test got_im == Are * Bim + Aim * Bre
    @test_throws ArgumentError ozaki_crt_gemm_2m(Are, Aim, Bre, Bim,
                                                  BigInt[5, 13], BigInt[1, 5])
    @test_throws ArgumentError ozaki_crt_gemm_2m(Are, Aim, Bre, Bim,
                                                  BigInt[4, 13], BigInt[1, 5])
end

@testset "complex Cline Drazin iteration routed through 2M CRT" begin
    A_re = BigInt[0 1 0; 0 0 0; 0 0 1]
    A_im = zeros(BigInt, 3, 3)
    G_re = BigInt[0 0 0; 0 0 0; 0 0 1]
    G_im = zeros(BigInt, 3, 3)
    moduli = BigInt[5, 13, 17]
    roots = BigInt[2, 5, 4]

    D_re, D_im = ozaki_cline_drazin_lift_2m(A_re, A_im, G_re, G_im,
                                             2, 5, moduli, roots)
    @test D_re == G_re
    @test iszero(D_im)
    @test A_re * D_re == D_re * A_re
    @test D_re * A_re * D_re == D_re
    @test A_re^3 * D_re == A_re^2
end

@testset "approximate-seed finite Cline residual through 2M CRT" begin
    A_re = BigInt[1;;]
    A_im = zeros(BigInt, 1, 1)
    D_re = BigInt[1;;]
    D_im = zeros(BigInt, 1, 1)
    G_re = zeros(BigInt, 1, 1) # Deliberately not a reflexive inverse seed.
    G_im = zeros(BigInt, 1, 1)
    moduli = BigInt[5, 13, 17]
    roots = BigInt[2, 5, 4]

    for steps in (0, 1, 4)
        lift_re, lift_im = ozaki_cline_drazin_lift_2m(
            A_re, A_im, G_re, G_im, 0, steps, moduli, roots)
        err_re, err_im = ozaki_cline_drazin_error_residual_2m(
            A_re, A_im, D_re, D_im, G_re, G_im, 0, steps, moduli, roots)
        @test lift_re - D_re == err_re
        @test lift_im - D_im == err_im
        @test err_re == BigInt[-1;;]
        @test iszero(err_im)
    end

    # A nontrivial index-two Jordan chain checks large residual exponents. The
    # power 2^40 is evaluated by repeated squaring, while the zero seed keeps
    # each Newton--Schulz update exact and bounded.
    A = BigInt[0 1 0; 0 0 0; 0 0 1]
    D = BigInt[0 0 0; 0 0 0; 0 0 1]
    G = zeros(BigInt, 3, 3)
    for steps in (20, 40)
        lift_re, lift_im = ozaki_cline_drazin_lift_2m(
            A, zeros(BigInt, 3, 3), G, G, 2, steps, moduli, roots)
        err_re, err_im = ozaki_cline_drazin_error_residual_2m(
            A, zeros(BigInt, 3, 3), D, G, G, G, 2, steps, moduli, roots)
        @test lift_re - D == err_re
        @test lift_im == err_im
        @test err_re == -D
        @test iszero(err_im)
    end
end

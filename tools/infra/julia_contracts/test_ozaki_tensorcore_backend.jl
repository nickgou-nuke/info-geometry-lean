# SPDX-License-Identifier: Apache-2.0
using Test
using LinearAlgebra
include("OzakiDrazinIteration.jl")
using .OzakiDrazinIteration

const CUDA_LIBRARY = get(ENV, "INFO_GEOMETRY_OZAKI_CUDA_LIBRARY", "")

@testset "cuBLAS INT8 Tensor Op Ozaki/Drazin path" begin
    if isempty(CUDA_LIBRARY)
        @test_skip "set INFO_GEOMETRY_OZAKI_CUDA_LIBRARY to a built CUDA backend"
    else
        backend = Int8TensorCore(CUDA_LIBRARY)
        try
            moduli = BigInt[256, 255, 253, 251]
            A = BigInt[1 2 -1; 0 1 3; -2 0 1]
            B = BigInt[2 1; -1 0; 1 3]
            @test ozaki_crt_gemm_tensorcore(A, B, moduli, backend) == A * B

            # A has a square-zero 2x2 block and a one-dimensional invertible
            # core. At index two, the exact Cline lift is diag(0, 0, 1).
            J = BigInt[0 1 0; 0 0 0; 0 0 1]
            G = BigInt[0 0 0; 0 0 0; 0 0 1]
            expected = BigInt[0 0 0; 0 0 0; 0 0 1]
            @test ozaki_cline_drazin_lift_tensorcore(
                J, G, 2, 1, moduli, backend) == expected

            odd_moduli = BigInt[5, 13, 17]
            roots = BigInt[2, 5, 4]
            Are = BigInt[2 -3; 5 1]
            Aim = BigInt[1 4; -2 3]
            Bre = BigInt[3 2; -1 4]
            Bim = BigInt[-2 1; 3 -1]
            product_re, product_im = ozaki_crt_gemm_2m_tensorcore(
                Are, Aim, Bre, Bim, odd_moduli, roots, backend)
            @test product_re == Are * Bre - Aim * Bim
            @test product_im == Are * Bim + Aim * Bre

            zero_imag = zeros(BigInt, size(J))
            nonzero_radical_imag = BigInt[0 1 0; 0 0 0; 0 0 0]
            got_re, got_im = ozaki_cline_drazin_lift_2m_tensorcore(
                J, nonzero_radical_imag, G, zero_imag, 2, 1,
                odd_moduli, roots, backend)
            @test got_re == expected
            @test iszero(got_im)

            # The finite error identity also holds for a genuinely approximate
            # seed and multiple Newton--Schulz steps. Its complex components are
            # checked against the independently expressed Cline residual.
            D_im = zeros(BigInt, size(J))
            G_approx_re = 2 .* expected
            G_approx_im = copy(nonzero_radical_imag)
            lift_re, lift_im = ozaki_cline_drazin_lift_2m_tensorcore(
                J, nonzero_radical_imag, G_approx_re, G_approx_im,
                2, 2, odd_moduli, roots, backend)
            err_re, err_im = ozaki_cline_drazin_error_residual_2m_tensorcore(
                J, nonzero_radical_imag, expected, D_im,
                G_approx_re, G_approx_im, 2, 2, odd_moduli, roots, backend)
            @test err_re == lift_re - expected
            @test err_im == lift_im - D_im
        finally
            close!(backend)
        end
    end
end

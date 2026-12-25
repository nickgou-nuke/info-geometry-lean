using Test
using LinearAlgebra

"""
Build a real defective matrix by conjugating an invertible oscillator and an
index-two nilpotent Jordan block. Return its exact-form Drazin inverse, obtained
by conjugating the inverse on the oscillator block and zero on the radical.

Floating-point similarity transforms make the identities approximate at
machine precision; the tests below use residual tolerances accordingly.
"""
function defective_drazin_pair()
    core = [0.0 2.0; -2.0 0.0]
    radical = [0.0 1.0; 0.0 0.0]

    block = zeros(4, 4)
    block[1:2, 1:2] .= core
    block[3:4, 3:4] .= radical

    change = [1.0 0.5 0.0 0.2;
              0.0 1.0 0.3 0.0;
              0.2 0.0 1.0 0.5;
              0.1 0.0 0.0 1.0]
    change_inv = inv(change)

    drazin_block = zeros(4, 4)
    drazin_block[1:2, 1:2] .= inv(core)

    return change * block * change_inv,
           change * drazin_block * change_inv
end

@testset "Drazin core and Moore-Penrose range projectors under time evolution" begin
    M, M_D = defective_drazin_pair()
    identity = Matrix{Float64}(I, size(M, 1), size(M, 2))

    P_core = M * M_D
    P_mp = M * pinv(M)

    # The example is defective and non-normal. Both ranges are invariant here,
    # but the Moore-Penrose orthogonal complement is not; hence its projector
    # fails the two-sided intertwining identity by mixing complement into range.
    @test norm(M * M_D - M_D * M) < 1e-12
    @test norm(M^3 * M_D - M^2) < 1e-12
    @test norm(M_D * M * M_D - M_D) < 1e-12
    @test norm(P_core * P_core - P_core) < 1e-12
    @test norm(M * P_core - P_core * M) < 1e-12
    @test norm(M * M' - M' * M) > 1e-3
    @test norm(M * P_mp - P_mp * M) > 1e-6

    for t in (0.1, 0.5, 1.0, 2.0)
        evolution = exp(t * M)
        @test norm(evolution * P_core - P_core * evolution) < 1e-11
        @test norm((identity - P_core) * evolution * P_core) < 1e-11
        @test norm(evolution * P_mp - P_mp * evolution) > 1e-6
        @test norm((identity - P_mp) * evolution * P_mp) < 1e-11
        @test norm(P_mp * evolution * (identity - P_mp)) > 1e-6
    end
end

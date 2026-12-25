using Test
include("OzakiNarainLeechCRT.jl")
using .OzakiNarainLeechCRT

@testset "diagonal null shear through CRT residue channels" begin
    w = BigInt.(vcat(collect(0:24), [70]))
    eta = BigInt.(vcat(fill(1, 25), [-1]))
    @test sum(eta .* w .^ 2) == 0

    direct = diagonal_null_shear_matrix(w, eta)
    @test size(direct) == (26, 26)
    @test iszero(direct * direct)

    moduli = BigInt[251, 241, 239]
    result = conway_diagonal_null_shear_crt(moduli)
    @test result.shear == direct
    @test result.null_vector == w
    @test result.is_square_zero
    @test result.exact_square_is_zero
    @test all(iszero, Iterators.flatten(result.square_channels))

    @test_throws ArgumentError null_shear_crt_channels(reshape(BigInt[1, 0, 0, 1], 2, 2), [15, 21])
    @test_throws DomainError conway_diagonal_null_shear_crt([127, 257])
end

println("Ozaki Narain/Leech CRT channel checks passed")

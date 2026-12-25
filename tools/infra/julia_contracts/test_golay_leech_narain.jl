using Test
include("GolayLeechNarain.jl")
using .GolayLeechNarain

@testset "Extended binary Golay finite code" begin
    words = UInt32[]
    for message in 0:4095
        word = encode_golay(message)
        push!(words, word)
        @test is_golay_codeword(word)
        @test golay_weight(word) % 4 == 0
    end
    @test length(unique(words)) == 4096
    @test minimum(golay_weight(word) for word in words if !iszero(word)) == 8
    weights = golay_weight.(words)
    weight_enumerator = Dict(weight => count(==(weight), weights)
                             for weight in unique(weights))
    @test weight_enumerator == Dict(0 => 1, 8 => 759, 12 => 2576,
                                    16 => 759, 24 => 1)
    @test !is_golay_codeword(UInt32(1))
end

@testset "Leech numerator and bounded Morton encoding" begin
    octad = encode_golay(1)
    vector = [((octad >> i) & 1) == 1 ? 2 : 0 for i in 0:23]
    @test count(iszero, vector) == 16
    @test is_leech_numerator(vector)
    @test leech_numerator_norm_sq(vector) == 4
    @test is_leech_numerator(zeros(Int, 24))
    @test !is_leech_numerator([2, 2, zeros(Int, 22)...])
    @test !is_leech_numerator([4, zeros(Int, 23)...])

    spec = make_leech24_word_spec()
    packed = pack_leech_numerator(spec, vector)
    @test unpack_leech_word(spec, packed) == BigInt.(vector)
    @test_throws ArgumentError pack_leech_numerator(spec, [8, zeros(Int, 23)...])
end

@testset "Three-word bounded Narain encoding" begin
    spec = make_narain24_spec()
    octad = encode_golay(1)
    x = [((octad >> i) & 1) == 1 ? 2 : 0 for i in 0:23]
    row = pack_narain24(spec, x, x)
    n, w = unpack_narain24(spec, row)
    @test n == BigInt.(x)
    @test w == BigInt.(x)
    @test narain24_witt_quad(spec, row) == 4
    for axis in (1, 2, 17, 48)
        @test narain24_hop_minus(spec, narain24_hop_plus(spec, row, axis), axis) == row
    end
    @test_throws BoundsError narain24_hop_plus(spec, row, 49)
end

@testset "signed-byte Leech and Narain register layouts" begin
    octad = encode_golay(1)
    x = [((octad >> i) & 1) == 1 ? 2 : 0 for i in 0:23]

    leech_spec = make_leech24_u8_spec()
    leech_words = pack_leech24_u8(leech_spec, x)
    @test leech_words isa NTuple{3,UInt64}
    @test unpack_leech24_u8(leech_spec, leech_words) == BigInt.(x)

    narain_spec = make_narain24_u8_spec()
    words = pack_narain24_u8(narain_spec, x, x)
    @test words isa NTuple{6,UInt64}
    @test unpack_narain24_u8(narain_spec, words) == (BigInt.(x), BigInt.(x))
    @test narain24_witt_quad_u8(narain_spec, words) == 4
    @test narain24_sheet_swap_u8(narain24_sheet_swap_u8(words)) == words
    @test narain24_witt_quad_u8(narain_spec, narain24_sheet_swap_u8(words)) == 4
    for axis in (1, 8, 9, 24, 25, 32, 33, 48)
        @test narain24_hop_minus_u8(narain_spec,
              narain24_hop_plus_u8(narain_spec, words, axis), axis) == words
    end
    @test_throws ArgumentError pack_leech24_u8(leech_spec, [4, zeros(Int, 23)...])
    @test_throws ArgumentError pack_leech24_u8(leech_spec, [128, zeros(Int, 23)...])
end

@testset "Lucas null identity and cusp square-zero shear" begin
    @test lucas_conway_null_check()
    x = (BigInt[0 for _ in 1:24], BigInt(7), BigInt(-13))
    @test cusp_null_shear(x) == (zeros(BigInt, 24), BigInt(13), BigInt(0))
    @test cusp_null_shear_squared(x) == (zeros(BigInt, 24), BigInt(0), BigInt(0))
end

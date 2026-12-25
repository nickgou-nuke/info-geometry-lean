using Test
include("NarainBitwordLattice.jl")
using .NarainBitwordLattice

@testset "Packed signed Witt coordinates" begin
    for (d, b) in ((1, 3), (2, 3), (3, 2))
        spec = make_narain_spec(UInt64, d, b)
        lo, hi = -(1 << (b - 1)), (1 << (b - 1)) - 1
        values = collect(lo:hi)
        if d ≤ 2
            for n in Iterators.product(ntuple(_ -> values, d)...),
                w in Iterators.product(ntuple(_ -> values, d)...)
                word = pack_narain(spec, collect(n), collect(w))
                @test unpack_narain(spec, word) == (BigInt.(collect(n)), BigInt.(collect(w)))
                q = witt_quad(spec, word)
                @test witt_quad(spec, global_sheet_swap(spec, word)) == q
                for r in 1:d
                    @test witt_quad(spec, axis_sheet_swap(spec, word, r)) == q
                    plus_n = unpack_narain(spec, hop_n_plus(spec, word, r))
                    plus_w = unpack_narain(spec, hop_w_plus(spec, word, r))
                    @test mod(witt_quad(spec, hop_n_plus(spec, word, r)) - q, 1 << b) == mod(w[r], 1 << b)
                    @test mod(witt_quad(spec, hop_w_plus(spec, word, r)) - q, 1 << b) == mod(n[r], 1 << b)
                    @test hop_n_minus(spec, hop_n_plus(spec, word, r), r) == word
                    @test hop_w_minus(spec, hop_w_plus(spec, word, r), r) == word
                end
            end
        end
    end
end

@testset "Finite shear is modular; integer shear is exact" begin
    spec = make_narain_spec(UInt64, 2, 4)
    lo, hi = -8, 7
    for n1 in lo:hi, n2 in lo:hi, w1 in lo:hi, w2 in lo:hi
        word = pack_narain(spec, [n1, n2], [w1, w2])
        sheared = elementary_b_shear(spec, word, 1, 2)
        @test mod(witt_quad(spec, sheared) - witt_quad(spec, word), 16) == 0
    end
    B = BigInt[0 1; -1 0]
    for n1 in -12:12, n2 in -12:12, w1 in -12:12, w2 in -12:12
        n, w = BigInt[n1, n2], BigInt[w1, w2]
        ns, ws = integer_b_shear(n, w, B)
        @test sum(n .* w) == sum(ns .* ws)
    end
end

@testset "Word-width boundaries" begin
    spec64 = make_narain_spec(UInt64, 5, 6)
    spec128 = make_narain_spec(UInt128, 5, 8)
    n64 = BigInt[-32, -1, 0, 17, 31]
    w64 = BigInt[31, 0, -17, 1, -32]
    n128 = BigInt[-128, -1, 0, 17, 127]
    w128 = BigInt[127, 0, -17, 1, -128]
    @test unpack_narain(spec64, pack_narain(spec64, n64, w64)) == (n64, w64)
    @test unpack_narain(spec128, pack_narain(spec128, n128, w128)) == (n128, w128)
    @test_throws ArgumentError pack_narain(spec128, [128, 0, 0, 0, 0], zeros(Int, 5))

    # Exercise the signed decode boundary beyond the machine `Int` positive range.
    spec64lane = make_narain_spec(UInt128, 1, 64)
    lo64, hi64 = -(BigInt(1) << 63), (BigInt(1) << 63) - 1
    for n in (lo64, hi64), w in (lo64, hi64)
        point = pack_narain(spec64lane, [n], [w])
        @test unpack_narain(spec64lane, point) == (BigInt[n], BigInt[w])
    end
end

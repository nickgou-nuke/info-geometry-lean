using Test
include("CantorBitwordLattice.jl")
using .CantorBitwordLattice

@testset "Morton torus packing and hops" begin
    for (d, b) in ((1, 5), (2, 4), (3, 3), (4, 2))
        spec = make_morton_spec(UInt64, d, b)
        modulus = BigInt(1) << b
        nwords = 1 << (d * b)
        for raw in 0:(nwords - 1)
            word = UInt64(raw)
            coords = unpack_morton(spec, word)
            @test pack_morton(spec, coords) == word
            for axis in 1:d
                plus = unpack_morton(spec, hop_plus(spec, word, axis))
                minus = unpack_morton(spec, hop_minus(spec, word, axis))
                expected_plus = copy(coords)
                expected_minus = copy(coords)
                expected_plus[axis] = mod(expected_plus[axis] + 1, modulus)
                expected_minus[axis] = mod(expected_minus[axis] - 1, modulus)
                @test plus == expected_plus
                @test minus == expected_minus
            end
        end
    end
    spec = make_morton_spec(UInt64, 4, 4)
    for raw in 0:65535
        word = UInt64(raw)
        @test sheet_swap(spec, sheet_swap(spec, word)) == word
    end
    spec64 = make_morton_spec(UInt64, 8, 8)
    top = fill(BigInt(255), 8)
    packed_top = pack_morton(spec64, top)
    @test packed_top == typemax(UInt64)
    @test unpack_morton(spec64, hop_plus(spec64, packed_top, 7)) ==
        BigInt[255, 255, 255, 255, 255, 255, 0, 255]
    @test unpack_morton(spec64, hop_minus(spec64, zero(UInt64), 7)) ==
        BigInt[0, 0, 0, 0, 0, 0, 255, 0]
    @test sheet_swap(spec64, sheet_swap(spec64, packed_top)) == packed_top
    @test_throws ArgumentError make_morton_spec(UInt64, 9, 8)
end

@testset "Dilated arithmetic periodicity and carry cocycle" begin
    spec = make_morton_spec(UInt64, 5, 7)
    period = BigInt(1) << spec.b
    for x in BigInt(0):(period - 1)
        d = dilate_integer(spec, x)
        @test d == pack_morton(spec, [x, 0, 0, 0, 0])
        @test dilate_integer(spec, x + 19period) == d
    end
    for m in 1:20, x in 0:17, y in 0:17, z in 0:17
        result = carry_cocycle_identity(m, x, y, z)
        @test result.holds
        @test result.left == result.right
    end
    @test_throws ArgumentError carry_cocycle(0, 1, 2)
end

@testset "Fixed tuple of packed words" begin
    spec = make_morton_spec(UInt64, 3, 5)
    row = (pack_morton(spec, [1, 2, 3]), pack_morton(spec, [4, 5, 6]))
    moved = row_hop_plus(spec, row, 5)
    @test unpack_morton(spec, moved[1]) == BigInt[1, 2, 3]
    @test unpack_morton(spec, moved[2]) == BigInt[4, 6, 6]
    @test row_hop_minus(spec, moved, 5) == row
end

@testset "Contiguous SWAR torus addition" begin
    for (d, b) in ((1, 8), (2, 4), (3, 3), (4, 2))
        spec = make_contiguous_spec(UInt64, d, b)
        modulus = BigInt(1) << b
        nwords = 1 << (d * b)
        for xraw in 0:(nwords - 1), yraw in 0:(nwords - 1)
            x, y = UInt64(xraw), UInt64(yraw)
            got = unpack_contiguous(spec, parallel_torus_add(spec, x, y))
            xc, yc = unpack_contiguous(spec, x), unpack_contiguous(spec, y)
            @test got == mod.(xc .+ yc, modulus)
        end
    end
    spec64 = make_contiguous_spec(UInt64, 8, 8)
    x, y = typemax(UInt64), UInt64(1)
    @test unpack_contiguous(spec64, parallel_torus_add(spec64, x, y)) ==
        BigInt[0, 255, 255, 255, 255, 255, 255, 255]
end

@testset "Finite Morton torus Laplacian" begin
    spec = make_morton_spec(UInt64, 2, 2)
    values = collect(1:16)
    actual = zeros(Int, length(values))
    lattice_laplacian_apply!(actual, spec, values)
    expected = similar(actual)
    for address in 0:15
        coords = unpack_morton(spec, UInt64(address))
        total = -2 * spec.d * values[address + 1]
        for axis in 1:spec.d
            plus = copy(coords)
            minus = copy(coords)
            plus[axis] = mod(plus[axis] + 1, 1 << spec.b)
            minus[axis] = mod(minus[axis] - 1, 1 << spec.b)
            total += values[Int(pack_morton(spec, plus)) + 1]
            total += values[Int(pack_morton(spec, minus)) + 1]
        end
        expected[address + 1] = total
    end
    @test actual == expected
    @test sum(actual) == 0
    @test_throws DimensionMismatch lattice_laplacian_apply!(actual, spec, values[1:8])
end

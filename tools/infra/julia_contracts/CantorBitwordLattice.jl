module CantorBitwordLattice

export MortonWordSpec, make_morton_spec, pack_morton, unpack_morton,
       hop_plus, hop_minus, sheet_swap, row_hop_plus, row_hop_minus,
       dilate_integer, carry_cocycle, carry_cocycle_identity,
       ContiguousWordSpec, make_contiguous_spec, pack_contiguous,
       unpack_contiguous, parallel_torus_add, lattice_laplacian_apply!

"""Bit-interleaved packing of `d` unsigned coordinates of `b` bits each.

Axis `r` (zero based) occupies bit positions `r + d*k`, for `0 ≤ k < b`.
The represented set is the finite torus `(Z/2^b Z)^d`; no unbounded integer
lattice is represented by this fixed-width word.
"""
struct MortonWordSpec{U<:Unsigned}
    d::Int
    b::Int
    full_mask::U
    lane_masks::Vector{U}
    comp_masks::Vector{U}
end

function make_morton_spec(::Type{U}, d::Integer, b::Integer) where {U<:Unsigned}
    d ≥ 1 || throw(ArgumentError("d must be positive"))
    b ≥ 1 || throw(ArgumentError("b must be positive"))
    width = 8 * sizeof(U)
    bits = Int(d) * Int(b)
    bits ≤ width || throw(ArgumentError("d*b exceeds the word width"))
    full = bits == width ? typemax(U) : (one(U) << bits) - one(U)
    base = zero(U)
    for k in 0:(Int(b) - 1)
        base |= one(U) << (Int(d) * k)
    end
    lanes = [base << r for r in 0:(Int(d) - 1)]
    comps = [full & ~lane for lane in lanes]
    MortonWordSpec{U}(Int(d), Int(b), full, lanes, comps)
end

@inline function _coordinate_mask(::Type{U}, b::Int) where {U<:Unsigned}
    b == 8 * sizeof(U) ? typemax(U) : (one(U) << b) - one(U)
end

function pack_morton(spec::MortonWordSpec{U}, coords::AbstractVector{<:Integer})::U where {U}
    length(coords) == spec.d || throw(DimensionMismatch("coordinate count must equal d"))
    mask = _coordinate_mask(U, spec.b)
    word = zero(U)
    for r in 0:(spec.d - 1)
        x = BigInt(coords[r + 1])
        0 ≤ x ≤ BigInt(mask) || throw(ArgumentError("coordinate is outside [0, 2^b)"))
        ux = U(x)
        for k in 0:(spec.b - 1)
            if !iszero((ux >> k) & one(U))
                word |= one(U) << (spec.d * k + r)
            end
        end
    end
    word
end

function unpack_morton(spec::MortonWordSpec{U}, word::U)::Vector{BigInt} where {U}
    coords = fill(BigInt(0), spec.d)
    for r in 0:(spec.d - 1), k in 0:(spec.b - 1)
        if !iszero((word >> (spec.d * k + r)) & one(U))
            coords[r + 1] |= BigInt(1) << k
        end
    end
    coords
end

"""Place the low `b` bits of `x` at stride `d`; the result is in lane zero."""
function dilate_integer(spec::MortonWordSpec{U}, x::Integer)::U where {U}
    word = zero(U)
    ux = U(mod(BigInt(x), BigInt(1) << spec.b))
    for k in 0:(spec.b - 1)
        if !iszero((ux >> k) & one(U))
            word |= one(U) << (spec.d * k)
        end
    end
    word
end

"""Base-`m` carry for adding nonnegative natural representatives."""
function carry_cocycle(m::Integer, x::Integer, y::Integer)::BigInt
    m > 0 || throw(ArgumentError("base m must be positive"))
    x ≥ 0 && y ≥ 0 || throw(ArgumentError("carry inputs must be nonnegative"))
    div(BigInt(x) + BigInt(y), BigInt(m))
end

"""Evaluate both sides of the carry 2-cocycle identity."""
function carry_cocycle_identity(m::Integer, x::Integer, y::Integer, z::Integer)
    m > 0 || throw(ArgumentError("base m must be positive"))
    x ≥ 0 && y ≥ 0 && z ≥ 0 || throw(ArgumentError("carry inputs must be nonnegative"))
    M, X, Y, Z = BigInt(m), BigInt(x), BigInt(y), BigInt(z)
    left = carry_cocycle(M, X, Y) + carry_cocycle(M, mod(X + Y, M), Z)
    right = carry_cocycle(M, X, mod(Y + Z, M)) + carry_cocycle(M, Y, Z)
    (left=left, right=right, holds=left == right)
end

@inline function _check_axis(spec::MortonWordSpec, axis::Integer)
    1 ≤ axis ≤ spec.d || throw(BoundsError(1:spec.d, axis))
end

"""Increment one coordinate modulo `2^b`, directly in the packed word."""
@inline function hop_plus(spec::MortonWordSpec{U}, word::U, axis::Integer)::U where {U}
    _check_axis(spec, axis)
    lane, comp = spec.lane_masks[axis], spec.comp_masks[axis]
    step = one(U) << (axis - 1)
    ((((word | comp) + step) & lane) | (word & comp)) & spec.full_mask
end

"""Decrement one coordinate modulo `2^b`, directly in the packed word."""
@inline function hop_minus(spec::MortonWordSpec{U}, word::U, axis::Integer)::U where {U}
    _check_axis(spec, axis)
    lane, comp = spec.lane_masks[axis], spec.comp_masks[axis]
    step = one(U) << (axis - 1)
    ((((word & lane) - step) & lane) | (word & comp)) & spec.full_mask
end

"""Swap adjacent even/odd lanes; this is an involution when `d` is even."""
function sheet_swap(spec::MortonWordSpec{U}, word::U)::U where {U}
    iseven(spec.d) || throw(ArgumentError("sheet swap requires even d"))
    even = foldl(|, (spec.lane_masks[r] for r in 1:2:spec.d); init=zero(U))
    odd = foldl(|, (spec.lane_masks[r] for r in 2:2:spec.d); init=zero(U))
    (((word & even) << 1) | ((word & odd) >> 1)) & spec.full_mask
end

function row_hop_plus(spec::MortonWordSpec{U}, row::NTuple{K,U}, axis::Integer) where {K,U}
    1 ≤ axis ≤ spec.d * K || throw(BoundsError(1:(spec.d*K), axis))
    block, local_axis = divrem(axis - 1, spec.d)
    ntuple(i -> i == block + 1 ? hop_plus(spec, row[i], local_axis + 1) : row[i], Val(K))
end

function row_hop_minus(spec::MortonWordSpec{U}, row::NTuple{K,U}, axis::Integer) where {K,U}
    1 ≤ axis ≤ spec.d * K || throw(BoundsError(1:(spec.d*K), axis))
    block, local_axis = divrem(axis - 1, spec.d)
    ntuple(i -> i == block + 1 ? hop_minus(spec, row[i], local_axis + 1) : row[i], Val(K))
end

"""Contiguous `d`-lane packing with `b` bits per coordinate."""
struct ContiguousWordSpec{U<:Unsigned}
    d::Int
    b::Int
    full_mask::U
    low_mask::U
    high_mask::U
end

function make_contiguous_spec(::Type{U}, d::Integer, b::Integer) where {U<:Unsigned}
    d ≥ 1 || throw(ArgumentError("d must be positive"))
    b ≥ 1 || throw(ArgumentError("b must be positive"))
    width = 8 * sizeof(U)
    bits = Int(d) * Int(b)
    bits ≤ width || throw(ArgumentError("d*b exceeds the word width"))
    full = bits == width ? typemax(U) : (one(U) << bits) - one(U)
    high = zero(U)
    for lane in 0:(Int(d) - 1)
        high |= one(U) << (lane * Int(b) + Int(b) - 1)
    end
    ContiguousWordSpec{U}(Int(d), Int(b), full, full & ~high, high)
end

function pack_contiguous(spec::ContiguousWordSpec{U}, coords::AbstractVector{<:Integer})::U where {U}
    length(coords) == spec.d || throw(DimensionMismatch("coordinate count must equal d"))
    mask = _coordinate_mask(U, spec.b)
    word = zero(U)
    for lane in 0:(spec.d - 1)
        x = BigInt(coords[lane + 1])
        0 ≤ x ≤ BigInt(mask) || throw(ArgumentError("coordinate is outside [0, 2^b)"))
        word |= U(x) << (lane * spec.b)
    end
    word
end

function unpack_contiguous(spec::ContiguousWordSpec{U}, word::U)::Vector{BigInt} where {U}
    mask = BigInt(_coordinate_mask(U, spec.b))
    [ (BigInt(word) >> (lane * spec.b)) & mask for lane in 0:(spec.d - 1) ]
end

"""Simultaneous coordinatewise addition in `(Z/2^b Z)^d` using SWAR masks."""
@inline function parallel_torus_add(spec::ContiguousWordSpec{U}, x::U, y::U)::U where {U}
    low_sum = (x & spec.low_mask) + (y & spec.low_mask)
    high_sum = (x ⊻ y) & spec.high_mask
    (low_sum ⊻ high_sum) & spec.full_mask
end

"""Apply the graph Laplacian of the finite Morton-indexed torus in-place.

The state vector is indexed by packed coordinates `0:(2^(d*b)-1)`. This is a
finite simulation routine; it checks that the complete state fits in the
provided vectors before converting packed neighbors to `Int` indices.
"""
function lattice_laplacian_apply!(out::AbstractVector{T}, spec::MortonWordSpec{U},
                                  values::AbstractVector{T}) where {T,U}
    bits = spec.d * spec.b
    bits < Sys.WORD_SIZE - 1 ||
        throw(ArgumentError("state dimension is not representable by Int indexing"))
    expected = BigInt(1) << bits
    expected == length(values) == length(out) ||
        throw(DimensionMismatch("vectors must have length 2^(d*b)"))
    n = length(values)
    @inbounds for idx in 0:(n - 1)
        word = U(idx)
        acc = -2 * spec.d * values[idx + 1]
        for axis in 1:spec.d
            plus = Int(hop_plus(spec, word, axis)) + 1
            minus = Int(hop_minus(spec, word, axis)) + 1
            acc += values[plus] + values[minus]
        end
        out[idx + 1] = acc
    end
    out
end

end # module CantorBitwordLattice

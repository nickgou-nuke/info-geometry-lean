module NarainBitwordLattice

include("CantorBitwordLattice.jl")
using .CantorBitwordLattice

export NarainWordSpec, make_narain_spec, pack_narain, unpack_narain,
       witt_quad, hop_n_plus, hop_n_minus, hop_w_plus, hop_w_minus,
       global_sheet_swap, axis_sheet_swap, elementary_b_shear,
       integer_b_shear

"""Fixed-width signed-coordinate model of the finite torus `(Z/2^b Z)^(2d)`.

The packed word is a bounded residue representation, not an injective encoding
of the unbounded lattice `Z^(d,d)`. Integer coordinates are decoded in the
centered interval `[-2^(b-1), 2^(b-1)-1]`.
"""
struct NarainWordSpec{U<:Unsigned}
    d::Int
    b::Int
    morton::MortonWordSpec{U}
end

function make_narain_spec(::Type{U}, d::Integer, b::Integer) where {U<:Unsigned}
    d ≥ 1 || throw(ArgumentError("d must be positive"))
    b ≥ 2 || throw(ArgumentError("b must be at least 2 for signed coordinates"))
    morton = make_morton_spec(U, 2 * Int(d), Int(b))
    NarainWordSpec{U}(Int(d), Int(b), morton)
end

@inline _modulus(spec::NarainWordSpec) = BigInt(1) << spec.b
@inline _signed_bounds(spec::NarainWordSpec) =
    (-(BigInt(1) << (spec.b - 1)), (BigInt(1) << (spec.b - 1)) - 1)

function pack_narain(spec::NarainWordSpec{U}, n::AbstractVector{<:Integer},
                     w::AbstractVector{<:Integer})::U where {U}
    length(n) == spec.d && length(w) == spec.d ||
        throw(DimensionMismatch("n and w must each have length d"))
    lo, hi = _signed_bounds(spec)
    lanes = Vector{BigInt}(undef, 2 * spec.d)
    for r in 1:spec.d
        nr, wr = BigInt(n[r]), BigInt(w[r])
        lo ≤ nr ≤ hi || throw(ArgumentError("n coordinate outside signed b-bit range"))
        lo ≤ wr ≤ hi || throw(ArgumentError("w coordinate outside signed b-bit range"))
        lanes[2r - 1] = mod(nr, _modulus(spec))
        lanes[2r] = mod(wr, _modulus(spec))
    end
    pack_morton(spec.morton, lanes)
end

function unpack_narain(spec::NarainWordSpec{U}, word::U) where {U}
    raw = unpack_morton(spec.morton, word)
    modulus = _modulus(spec)
    half = modulus >> 1
    signed(x) = x ≥ half ? x - modulus : x
    n = [signed(raw[2r - 1]) for r in 1:spec.d]
    w = [signed(raw[2r]) for r in 1:spec.d]
    n, w
end

"""Integer-valued quadratic form on the centered representatives of a word."""
function witt_quad(spec::NarainWordSpec{U}, word::U)::BigInt where {U}
    n, w = unpack_narain(spec, word)
    sum((n[r] * w[r] for r in 1:spec.d); init=BigInt(0))
end

@inline function _hop_lane_plus(spec::MortonWordSpec{U}, word::U, axis::Int)::U where {U}
    lane, comp = spec.lane_masks[axis], spec.comp_masks[axis]
    step = one(U) << (axis - 1)
    ((((word | comp) + step) & lane) | (word & comp)) & spec.full_mask
end

@inline function _hop_lane_minus(spec::MortonWordSpec{U}, word::U, axis::Int)::U where {U}
    lane, comp = spec.lane_masks[axis], spec.comp_masks[axis]
    step = one(U) << (axis - 1)
    ((((word & lane) - step) & lane) | (word & comp)) & spec.full_mask
end

@inline function _check_coordinate(spec::NarainWordSpec, r::Integer)
    1 ≤ r ≤ spec.d || throw(BoundsError(1:spec.d, r))
end

@inline hop_n_plus(spec::NarainWordSpec{U}, word::U, r::Integer) where {U} =
    (_check_coordinate(spec, r); _hop_lane_plus(spec.morton, word, 2r - 1))
@inline hop_n_minus(spec::NarainWordSpec{U}, word::U, r::Integer) where {U} =
    (_check_coordinate(spec, r); _hop_lane_minus(spec.morton, word, 2r - 1))
@inline hop_w_plus(spec::NarainWordSpec{U}, word::U, r::Integer) where {U} =
    (_check_coordinate(spec, r); _hop_lane_plus(spec.morton, word, 2r))
@inline hop_w_minus(spec::NarainWordSpec{U}, word::U, r::Integer) where {U} =
    (_check_coordinate(spec, r); _hop_lane_minus(spec.morton, word, 2r))

"""Swap all `(n_r,w_r)` pairs; the centered integer Q is exactly invariant."""
@inline global_sheet_swap(spec::NarainWordSpec{U}, word::U) where {U} =
    sheet_swap(spec.morton, word)

function _swap_lanes(spec::MortonWordSpec{U}, word::U, a::Int, b::Int)::U where {U}
    ma, mb = spec.lane_masks[a], spec.lane_masks[b]
    keep = word & ~(ma | mb)
    shifted_a = a < b ? ((word & ma) << (b - a)) : ((word & ma) >> (a - b))
    shifted_b = b < a ? ((word & mb) << (a - b)) : ((word & mb) >> (b - a))
    (keep | shifted_a | shifted_b) & spec.full_mask
end

"""Add or subtract one packed source lane into a destination lane modulo `2^b`.

The complement mask sets the intervening bits to one for addition, so carries
propagate across them; subtraction masks both operands to the destination lane,
so borrows propagate across zero bits. Other lanes are restored unchanged.
"""
@inline function _dilated_add_lane(spec::MortonWordSpec{U}, word::U,
                                   dst::Int, src::Int, sign::Int)::U where {U}
    1 ≤ dst ≤ length(spec.lane_masks) || throw(BoundsError(spec.lane_masks, dst))
    1 ≤ src ≤ length(spec.lane_masks) || throw(BoundsError(spec.lane_masks, src))
    sign ∈ (-1, 1) || throw(ArgumentError("sign must be -1 or 1"))
    dst_lane, dst_comp = spec.lane_masks[dst], spec.comp_masks[dst]
    src_lane = spec.lane_masks[src]
    aligned = dst ≥ src ? ((word & src_lane) << (dst - src)) :
                           ((word & src_lane) >> (src - dst))
    updated = if sign == 1
        ((word | dst_comp) + aligned) & dst_lane
    else
        ((word & dst_lane) - aligned) & dst_lane
    end
    (updated | (word & dst_comp)) & spec.full_mask
end

"""Exchange `n_r` and `w_r` while fixing all other coordinates."""
function axis_sheet_swap(spec::NarainWordSpec{U}, word::U, r::Integer)::U where {U}
    _check_coordinate(spec, r)
    _swap_lanes(spec.morton, word, 2r - 1, 2r)
end

"""Elementary skew shear `(n_i,n_j) ↦ (n_i+w_j,n_j-w_i)` modulo `2^b`.

The packed result preserves the Witt quadratic form modulo `2^b`. Its centered
integer representative need not preserve the integer-valued form when a lane
wraps; use `integer_b_shear` for the unbounded integer action.
"""
function elementary_b_shear(spec::NarainWordSpec{U}, word::U,
                            i::Integer, j::Integer)::U where {U}
    _check_coordinate(spec, i); _check_coordinate(spec, j)
    i != j || throw(ArgumentError("shear requires distinct axes"))
    morton = spec.morton
    first = _dilated_add_lane(morton, word, 2i - 1, 2j, 1)
    _dilated_add_lane(morton, first, 2j - 1, 2i, -1)
end

"""Unbounded integer shear for a skew-symmetric matrix, with no fixed-width wrap."""
function integer_b_shear(n::AbstractVector{<:Integer}, w::AbstractVector{<:Integer},
                          B::AbstractMatrix{<:Integer})
    d = length(n)
    length(w) == d && size(B) == (d, d) || throw(DimensionMismatch("incompatible dimensions"))
    for i in 1:d, j in 1:d
        BigInt(B[j, i]) == -BigInt(B[i, j]) ||
            throw(ArgumentError("B must be skew-symmetric"))
    end
    nnew = [BigInt(n[i]) + sum((BigInt(B[i, j]) * BigInt(w[j]) for j in 1:d); init=BigInt(0))
            for i in 1:d]
    nnew, BigInt.(w)
end

end # module NarainBitwordLattice

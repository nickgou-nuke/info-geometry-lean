module GolayLeechNarain

include("NarainBitwordLattice.jl")
using .NarainBitwordLattice

const CBL = NarainBitwordLattice.CantorBitwordLattice
const NBL = NarainBitwordLattice

export encode_golay, is_golay_codeword, golay_weight,
       is_leech_numerator, leech_numerator_norm_sq,
       Leech24WordSpec, make_leech24_word_spec,
       pack_leech_numerator, unpack_leech_word,
       Narain24Spec, make_narain24_spec, pack_narain24, unpack_narain24,
       narain24_witt_quad, narain24_hop_plus, narain24_hop_minus,
       Leech24U8Spec, make_leech24_u8_spec, pack_leech24_u8, unpack_leech24_u8,
       Narain24U8Spec, make_narain24_u8_spec, pack_narain24_u8,
       unpack_narain24_u8, narain24_witt_quad_u8, narain24_sheet_swap_u8,
       narain24_hop_plus_u8, narain24_hop_minus_u8,
       lucas_conway_null_check, cusp_null_shear, cusp_null_shear_squared

const _GOLAY_GENERATOR_EXPONENTS = (0, 2, 4, 5, 6, 10, 11)

"""Encode the twelve low-order message bits using the cyclic Golay generator.

Coordinates 0–22 are the coefficients of `m(X)g(X)`; coordinate 23 is the
parity bit that makes the extended word even. This matches the cyclic
polynomial encoder in `ExtendedBinaryGolay.lean`.
"""
function encode_golay(message::Integer)::UInt32
    0 ≤ message < (1 << 12) || throw(ArgumentError("message must fit in 12 bits"))
    m = UInt16(message)
    word23 = UInt32(0)
    for i in 0:11
        if !iszero((m >> i) & UInt16(1))
            for e in _GOLAY_GENERATOR_EXPONENTS
                word23 ⊻= UInt32(1) << (i + e)
            end
        end
    end
    parity = count_ones(word23) & 1
    word23 | (UInt32(parity) << 23)
end

const _GOLAY_PARITY_CHECKS = ntuple(i -> encode_golay(UInt16(1) << (i - 1)), 12)

"""Check code membership by the twelve self-dual binary dot-product checks."""
function is_golay_codeword(word::UInt32)::Bool
    word & 0xff000000 == 0 || return false
    all(iszero(count_ones(word & check) & 1) for check in _GOLAY_PARITY_CHECKS)
end

golay_weight(word::UInt32)::Int = count_ones(word & 0x00ffffff)

"""Test membership in the exact integral Leech numerator carrier.

The two branches are the repo's `LeechLattice.evenNumerator` and
`oddNumerator`: `x = t + 2c + 4z`, where `t` is constant across all
coordinates, `c ∈ G₂₄`, and `sum(z) ≡ t (mod 2)`. This returns membership in
that explicitly scaled numerator model; it does not test arbitrary real Leech
lattice coordinates.
"""
function is_leech_numerator(x::AbstractVector{<:Integer})::Bool
    length(x) == 24 || return false
    xx = BigInt.(x)
    t = mod(xx[1], 2)
    all(mod(a, 2) == t for a in xx) || return false
    code_bits = UInt32(0)
    zsum = BigInt(0)
    for i in 0:23
        q = div(xx[i + 1] - t, 2)
        c = mod(q, 2)
        !iszero(c) && (code_bits |= UInt32(1) << i)
        zsum += div(xx[i + 1] - t - 2c, 4)
    end
    is_golay_codeword(code_bits) && mod(zsum, 2) == t
end

"""Squared norm in the conventional `1/√8` realization of the numerator."""
function leech_numerator_norm_sq(x::AbstractVector{<:Integer})::BigInt
    is_leech_numerator(x) || throw(ArgumentError("vector is not in the Leech numerator"))
    sum((BigInt(a)^2 for a in x); init=BigInt(0)) ÷ 8
end

"""A bounded signed 4-bit Morton encoding for a subset of numerator vectors."""
struct Leech24WordSpec
    morton::CBL.MortonWordSpec{UInt128}
end

make_leech24_word_spec() = Leech24WordSpec(CBL.make_morton_spec(UInt128, 24, 4))

function pack_leech_numerator(spec::Leech24WordSpec,
                              x::AbstractVector{<:Integer})::UInt128
    is_leech_numerator(x) || throw(ArgumentError("vector is not in the Leech numerator"))
    lo, hi = -8, 7
    all(lo ≤ a ≤ hi for a in x) ||
        throw(ArgumentError("coordinate is outside this bounded signed 4-bit encoding"))
    residues = [mod(BigInt(a), 16) for a in x]
    CBL.pack_morton(spec.morton, residues)
end

function unpack_leech_word(spec::Leech24WordSpec, word::UInt128)::Vector{BigInt}
    raw = CBL.unpack_morton(spec.morton, word)
    [a ≥ 8 ? a - 16 : a for a in raw]
end

"""Three-word, 4-bit-per-lane encoding of bounded pairs in `Z^24 × Z^24`.

Each `UInt64` stores eight `(nᵢ,wᵢ)` pairs. The representation is a finite
residue box, not the unbounded lattice `Λ₂₄ × Λ₂₄`.
"""
struct Narain24Spec
    block::NBL.NarainWordSpec{UInt64}
end

make_narain24_spec() = Narain24Spec(NBL.make_narain_spec(UInt64, 8, 4))

function pack_narain24(spec::Narain24Spec, n::AbstractVector{<:Integer},
                       w::AbstractVector{<:Integer})::NTuple{3,UInt64}
    length(n) == 24 && length(w) == 24 ||
        throw(DimensionMismatch("both coordinate vectors must have length 24"))
    ntuple(3) do block
        first = 8(block - 1) + 1
        last = first + 7
        NBL.pack_narain(spec.block, n[first:last], w[first:last])
    end
end

function unpack_narain24(spec::Narain24Spec, row::NTuple{3,UInt64})
    n = Vector{BigInt}(undef, 24)
    w = Vector{BigInt}(undef, 24)
    for block in 1:3
        nb, wb = NBL.unpack_narain(spec.block, row[block])
        first = 8(block - 1) + 1
        n[first:first+7] .= nb
        w[first:first+7] .= wb
    end
    n, w
end

function narain24_witt_quad(spec::Narain24Spec, row::NTuple{3,UInt64})::BigInt
    n, w = unpack_narain24(spec, row)
    numerator = sum((n[i] * w[i] for i in 1:24); init=BigInt(0))
    rem(numerator, 8) == 0 ||
        throw(ArgumentError("the scaled Leech pairing is not integral for these coordinates"))
    div(numerator, 8)
end

function narain24_hop_plus(spec::Narain24Spec, row::NTuple{3,UInt64}, axis::Integer)
    1 ≤ axis ≤ 48 || throw(BoundsError(1:48, axis))
    wordspec = spec.block.morton
    block, local_axis = divrem(axis - 1, 16)
    ntuple(i -> i == block + 1 ? CBL.hop_plus(wordspec, row[i], local_axis + 1) : row[i], 3)
end

function narain24_hop_minus(spec::Narain24Spec, row::NTuple{3,UInt64}, axis::Integer)
    1 ≤ axis ≤ 48 || throw(BoundsError(1:48, axis))
    wordspec = spec.block.morton
    block, local_axis = divrem(axis - 1, 16)
    ntuple(i -> i == block + 1 ? CBL.hop_minus(wordspec, row[i], local_axis + 1) : row[i], 3)
end

"""Three-word signed-byte encoding of 24 bounded Leech numerator coordinates.

Each word Morton-packs eight coordinates with eight bits per coordinate. The
encoding is injective only on the signed byte box; membership in the actual
numerator is checked separately by `is_leech_numerator`.
"""
struct Leech24U8Spec
    block::CBL.MortonWordSpec{UInt64}
end

make_leech24_u8_spec() = Leech24U8Spec(CBL.make_morton_spec(UInt64, 8, 8))

function pack_leech24_u8(spec::Leech24U8Spec,
                         x::AbstractVector{<:Integer})::NTuple{3,UInt64}
    length(x) == 24 || throw(DimensionMismatch("a Leech numerator vector has 24 coordinates"))
    is_leech_numerator(x) || throw(ArgumentError("coordinates are not in the repository Leech numerator"))
    all(-128 ≤ BigInt(a) ≤ 127 for a in x) ||
        throw(ArgumentError("coordinate is outside signed 8-bit range"))
    ntuple(block -> begin
        first = 8(block - 1) + 1
        raw = [mod(BigInt(x[i]), 256) for i in first:(first + 7)]
        CBL.pack_morton(spec.block, raw)
    end, 3)
end

function unpack_leech24_u8(spec::Leech24U8Spec,
                           words::NTuple{3,UInt64})::Vector{BigInt}
    out = Vector{BigInt}(undef, 24)
    for block in 1:3
        raw = CBL.unpack_morton(spec.block, words[block])
        first = 8(block - 1) + 1
        for local_ix in 1:8
            u = raw[local_ix]
            out[first + local_ix - 1] = u ≥ 128 ? u - 256 : u
        end
    end
    out
end

"""Six-word signed-byte representation of a bounded pair from the Leech
numerator carrier. Three words store each member; no claim of unimodularity is
encoded by this storage type.
"""
struct Narain24U8Spec
    leech::Leech24U8Spec
end

make_narain24_u8_spec() = Narain24U8Spec(make_leech24_u8_spec())

function pack_narain24_u8(spec::Narain24U8Spec, n::AbstractVector{<:Integer},
                          w::AbstractVector{<:Integer})::NTuple{6,UInt64}
    nn = pack_leech24_u8(spec.leech, n)
    ww = pack_leech24_u8(spec.leech, w)
    (nn..., ww...)
end

function unpack_narain24_u8(spec::Narain24U8Spec,
                            words::NTuple{6,UInt64})
    unpack_leech24_u8(spec.leech, (words[1], words[2], words[3])),
    unpack_leech24_u8(spec.leech, (words[4], words[5], words[6]))
end

function narain24_witt_quad_u8(spec::Narain24U8Spec,
                               words::NTuple{6,UInt64})::BigInt
    n, w = unpack_narain24_u8(spec, words)
    numerator = sum((n[i] * w[i] for i in 1:24); init=BigInt(0))
    rem(numerator, 8) == 0 ||
        throw(ArgumentError("the scaled Leech pairing is not integral for these coordinates"))
    div(numerator, 8)
end

"""Exchange the two three-word sheets. This preserves the paired integral
form when the inputs are members of the chosen scaled numerator lattice.
"""
@inline narain24_sheet_swap_u8(words::NTuple{6,UInt64})::NTuple{6,UInt64} =
    (words[4], words[5], words[6], words[1], words[2], words[3])

function _narain24_u8_hop(spec::Narain24U8Spec, words::NTuple{6,UInt64},
                          axis::Integer, forward::Bool)
    1 ≤ axis ≤ 48 || throw(BoundsError(1:48, axis))
    side_axis = axis ≤ 24 ? axis : axis - 24
    sheet_offset = axis ≤ 24 ? 0 : 3
    block, lane = divrem(side_axis - 1, 8)
    word_index = sheet_offset + block + 1
    new_word = forward ? CBL.hop_plus(spec.leech.block, words[word_index], lane + 1) :
                         CBL.hop_minus(spec.leech.block, words[word_index], lane + 1)
    ntuple(i -> i == word_index ? new_word : words[i], 6)
end

"""Increment one ambient signed-byte coordinate modulo 256.

This word operation does not preserve the Golay congruence conditions in
general, so it is a packed-coordinate operation rather than a Leech-lattice
translation.
"""
narain24_hop_plus_u8(spec::Narain24U8Spec, words::NTuple{6,UInt64}, axis::Integer) =
    _narain24_u8_hop(spec, words, axis, true)

"""Decrement one ambient signed-byte coordinate modulo 256; see
`narain24_hop_plus_u8` for the membership boundary.
"""
narain24_hop_minus_u8(spec::Narain24U8Spec, words::NTuple{6,UInt64}, axis::Integer) =
    _narain24_u8_hop(spec, words, axis, false)

"""Exact integer identity `sum(0:24 .^ 2) = 70^2`; no lattice claim is attached."""
function lucas_conway_null_check()::Bool
    sum(BigInt(i)^2 for i in 0:24) == BigInt(70)^2
end

"""Rank-one square-zero shear in the repo's `Leech numerator × II₁,₁` carrier.

The coordinates are `(a,u,v)` and the chosen null vector is `(0,1,0)`;
the Lorentzian pairing with it is `-v`, hence its shear is `(0,-v,0)`.
The quotient `weylPerp / weylLine` is separately proved in
`LorentzianLeechII125.lean`; it is not the Drazin core projection.
"""
cusp_null_shear(x::Tuple{<:AbstractVector{<:Integer},<:Integer,<:Integer}) =
    (zeros(BigInt, length(x[1])), -BigInt(x[3]), BigInt(0))

cusp_null_shear_squared(x::Tuple{<:AbstractVector{<:Integer},<:Integer,<:Integer}) =
    cusp_null_shear(cusp_null_shear(x))

end # module GolayLeechNarain

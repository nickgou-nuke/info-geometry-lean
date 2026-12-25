module OzakiNarainLeechCRT

include("OzakiDrazinIteration.jl")
using .OzakiDrazinIteration

const OD = OzakiDrazinIteration

export diagonal_null_shear_matrix,
       null_shear_crt_channels,
       conway_diagonal_null_shear_crt,
       verify_conway_crt_shear

"""Rank-one null shear `N = w * (η .* w)'` for a diagonal integral form.

The coordinates and diagonal coefficients are promoted to `BigInt`. This
models an integral diagonal quadratic module. It does not identify that model
with the repository's even unimodular `II125` carrier.
"""
function diagonal_null_shear_matrix(w::AbstractVector{<:Integer},
                                    eta::AbstractVector{<:Integer})::Matrix{BigInt}
    length(w) == length(eta) || throw(DimensionMismatch("w and eta must have equal lengths"))
    ww, ee = BigInt.(w), BigInt.(eta)
    all(s -> abs(s) == 1, ee) ||
        throw(ArgumentError("diagonal signature coefficients must be +1 or -1"))
    ww * transpose(ee .* ww)
end

function _validate_channel_moduli(moduli::AbstractVector{<:Integer})
    ms = BigInt.(moduli)
    length(ms) > 0 || throw(ArgumentError("at least one modulus is required"))
    all(m -> 1 < m ≤ 256, ms) ||
        throw(DomainError(ms, "signed INT8 modular channels require 1 < m ≤ 256"))
    for i in eachindex(ms), j in firstindex(ms):i-1
        gcd(ms[i], ms[j]) == 1 ||
            throw(ArgumentError("CRT channel moduli must be pairwise coprime"))
    end
    ms
end

function _channel_product(A::Matrix{BigInt}, B::Matrix{BigInt}, m::BigInt,
                          backend::Nothing)
    Ap = map(x -> OD.signed_symmetric_center(x, m), A)
    Bp = map(x -> OD.signed_symmetric_center(x, m), B)
    mod.(Ap * Bp, m)
end

function _channel_product(A::Matrix{BigInt}, B::Matrix{BigInt}, m::BigInt,
                          backend::OD.Int8TensorCore)
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    size(A, 2) < 2^17 || throw(DomainError(size(A, 2), "INT32 channel accumulation bound exceeded"))
    Ap = map(x -> Int8(OD.signed_symmetric_center(x, m)), A)
    Bp = map(x -> Int8(OD.signed_symmetric_center(x, m)), B)
    C = OD.ozaki_int8_tensor_gemm(backend, Ap, Bp)
    mod.(BigInt.(C), m)
end

"""Compute `N² mod m` independently in every CRT channel.

The returned Boolean certifies channelwise square-zero for the supplied
integer matrix. No CRT uniqueness bound is needed to conclude that each
residue is zero; reconstructing a general nonzero product still requires a
strict centered-range bound.
"""
function null_shear_crt_channels(N::AbstractMatrix{<:Integer},
                                 moduli::AbstractVector{<:Integer};
                                 backend::Union{Nothing,OD.Int8TensorCore}=nothing)
    size(N, 1) == size(N, 2) || throw(DimensionMismatch("N must be square"))
    ms = _validate_channel_moduli(moduli)
    N0 = BigInt.(N)
    channels = map(ms) do m
        _channel_product(N0, N0, m, backend)
    end
    return (moduli=ms, square_channels=channels,
            is_square_zero=all(iszero, Iterators.flatten(channels)))
end

"""Form the Conway diagonal null shear and evaluate its residue channels.

The metric is `diag(+1,…,+1,-1)` on the integer coordinate module of
dimension 26. When called with a backend, the channel products dispatch to
the existing cuBLAS signed INT8 Tensor Op entry point.
"""
function conway_diagonal_null_shear_crt(
        moduli::AbstractVector{<:Integer};
        backend::Union{Nothing,OD.Int8TensorCore}=nothing)
    w = BigInt.(vcat(collect(0:24), [70]))
    eta = BigInt.(vcat(fill(1, 25), [-1]))
    sum(eta .* w .^ 2) == 0 || error("the diagonal vector is not null")
    N = if backend === nothing
        OD.ozaki_crt_gemm(reshape(w, 26, 1), reshape(eta .* w, 1, 26), moduli)
    else
        OD.ozaki_crt_gemm_tensorcore(
            reshape(w, 26, 1), reshape(eta .* w, 1, 26), moduli, backend)
    end
    result = null_shear_crt_channels(N, moduli; backend)
    return merge(result, (null_vector=w, shear=N, exact_square_is_zero=iszero(N * N)))
end

function verify_conway_crt_shear(moduli::AbstractVector{<:Integer};
                                 backend::Union{Nothing,OD.Int8TensorCore}=nothing)
    result = conway_diagonal_null_shear_crt(moduli; backend)
    result.is_square_zero && result.exact_square_is_zero
end

end # module OzakiNarainLeechCRT

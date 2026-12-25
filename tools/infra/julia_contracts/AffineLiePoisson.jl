# SPDX-License-Identifier: Apache-2.0
"""
    AffineLiePoisson

Finite-dimensional coefficient realization of an affine Lie–Poisson pairing.
The structure tensor convention is `C[i,j,k] =` the coefficient of basis
vector `k` in `[eᵢ,eⱼ]`; `theta[i,j]` is the matrix of an alternating
2-cocycle.  The module computes the bracket and its coefficient functional
without choosing a metric on the coefficient space.
"""
module AffineLiePoisson

using LinearAlgebra

export lie_bracket_coordinates,
       affine_lie_poisson_bracket,
       affine_coadjoint_action,
       affine_casimir_defect

function _check_shapes(mu, C, theta, x, y)
    n = length(mu)
    size(C) == (n, n, n) || throw(DimensionMismatch("structure tensor must be n×n×n"))
    size(theta) == (n, n) || throw(DimensionMismatch("2-form matrix must be n×n"))
    length(x) == n && length(y) == n ||
        throw(DimensionMismatch("coefficient vectors must have length n"))
    return n
end

"""Coordinates of `[x,y]` under the `C[i,j,k]` convention."""
function lie_bracket_coordinates(C::AbstractArray{<:Real,3}, x::AbstractVector{<:Real},
                                 y::AbstractVector{<:Real})
    n = length(x)
    size(C) == (n, n, n) || throw(DimensionMismatch("structure tensor must be n×n×n"))
    length(y) == n || throw(DimensionMismatch("coefficient vectors must have length n"))
    out = zeros(promote_type(eltype(C), eltype(x), eltype(y)), n)
    for k in 1:n, i in 1:n, j in 1:n
        out[k] += x[i] * y[j] * C[i, j, k]
    end
    return out
end

"""Evaluate `μ([x,y]) + Θ(x,y)` for finite coordinate data."""
function affine_lie_poisson_bracket(mu::AbstractVector{<:Real},
                                    C::AbstractArray{<:Real,3},
                                    theta::AbstractMatrix{<:Real},
                                    x::AbstractVector{<:Real},
                                    y::AbstractVector{<:Real})
    _check_shapes(mu, C, theta, x, y)
    return dot(mu, lie_bracket_coordinates(C, x, y)) + dot(x, theta * y)
end

"""Coordinates of the coadjoint infinitesimal action `ad*_x μ`, with sign `-μ([x,·])`."""
function affine_coadjoint_action(mu::AbstractVector{<:Real},
                                 C::AbstractArray{<:Real,3},
                                 x::AbstractVector{<:Real})
    n = length(mu)
    size(C) == (n, n, n) || throw(DimensionMismatch("structure tensor must be n×n×n"))
    length(x) == n || throw(DimensionMismatch("coefficient vector must have length n"))
    out = zeros(promote_type(eltype(mu), eltype(C), eltype(x)), n)
    for j in 1:n, i in 1:n, k in 1:n
        out[j] -= x[i] * C[i, j, k] * mu[k]
    end
    return out
end

"""
    affine_casimir_defect(mu, C, theta, β)

Return the coefficients of `Y ↦ μ([β,Y]) + Θ(β,Y)`.  The affine Casimir
condition is the zero vector condition; equivalently,
`ad*_β μ = transpose(theta) * β` under the conventions above.
"""
function affine_casimir_defect(mu::AbstractVector{<:Real},
                               C::AbstractArray{<:Real,3},
                               theta::AbstractMatrix{<:Real},
                               beta::AbstractVector{<:Real})
    _check_shapes(mu, C, theta, beta, beta)
    return -affine_coadjoint_action(mu, C, beta) + transpose(theta) * beta
end

end # module

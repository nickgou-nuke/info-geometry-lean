# SPDX-License-Identifier: Apache-2.0
"""
    MetriplecticBrackets

Finite-dimensional matrix realization of two bilinear brackets
`{f,g} = ∇f' J ∇g` and `(f,g) = ∇f' G ∇g`, where `J` is skew-symmetric
and `G` is symmetric positive semidefinite. `rates` evaluates the combined
bracket along the sum of two supplied gradients. The returned residuals let a
caller check the Casimir-kernel conditions numerically; they are diagnostics,
not formal proofs or symbolic identities.
"""
module MetriplecticBrackets

using LinearAlgebra

export bracket, rates, casimir_residuals

function _check(J::AbstractMatrix{<:Real}, G::AbstractMatrix{<:Real},
                x::AbstractVector{<:Real}, y::AbstractVector{<:Real}; atol=1e-12)
    n, m = size(J)
    n == m || throw(DimensionMismatch("Poisson matrix must be square"))
    size(G) == (n, n) || throw(DimensionMismatch("metric matrix must match Poisson matrix"))
    length(x) == n && length(y) == n ||
        throw(DimensionMismatch("gradients must match bracket dimension"))
    isapprox(J, -transpose(J); atol=atol, rtol=atol) ||
        throw(ArgumentError("Poisson matrix must be skew-symmetric"))
    isapprox(G, transpose(G); atol=atol, rtol=atol) ||
        throw(ArgumentError("metric matrix must be symmetric"))
    λmin = minimum(eigvals(Symmetric(Matrix{Float64}(G))))
    λmin >= -atol || throw(ArgumentError("metric matrix must be positive semidefinite"))
    return n
end

"""Evaluate a bilinear bracket from its coefficient matrix."""
function bracket(K::AbstractMatrix{<:Real}, x::AbstractVector{<:Real},
                 y::AbstractVector{<:Real})
    size(K, 1) == size(K, 2) || throw(DimensionMismatch("bracket matrix must be square"))
    size(K, 1) == length(x) == length(y) ||
        throw(DimensionMismatch("vectors must match bracket dimension"))
    return dot(x, K * y)
end

"""
    casimir_residuals(J, G, gradH, gradS)

Return residuals for the algebraic conditions `J*gradS = 0` and `G*gradH = 0`.
"""
function casimir_residuals(J::AbstractMatrix{<:Real}, G::AbstractMatrix{<:Real},
                           gradH::AbstractVector{<:Real}, gradS::AbstractVector{<:Real})
    _check(J, G, gradH, gradS)
    return (poisson_entropy=norm(J * gradS), metric_energy=norm(G * gradH))
end

"""
    rates(J, G, gradH, gradS)

Evaluate rates induced by the combined bracket on the two linear observables
with gradients `gradH` and `gradS`. The result separates the pure skew part
from the symmetric contribution, exposing that the Poisson contribution to
the second observable is zero when it is a Casimir.
"""
function rates(J::AbstractMatrix{<:Real}, G::AbstractMatrix{<:Real},
               gradH::AbstractVector{<:Real}, gradS::AbstractVector{<:Real})
    _check(J, G, gradH, gradS)
    total_gradient = gradH + gradS
    vector = (J + G) * total_gradient
    return (
        energy = dot(gradH, vector),
        entropy = dot(gradS, vector),
        poisson_entropy = dot(gradS, J * gradH),
        metric_entropy = dot(gradS, G * gradS),
    )
end

end # module

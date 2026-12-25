module PositiveDefiniteHilbertMetric

using LinearAlgebra

export hilbert_distance

"""
    hilbert_distance(A, B; symmetry_tol=nothing)

Compute the Hilbert projective distance on the cone of real symmetric positive
definite matrices:

    d_H(A,B) = log(λ_max(B⁻¹/² A B⁻¹/²) / λ_min(B⁻¹/² A B⁻¹/²)).

The normalization matches `normalizedSymmMat B A` in
`InfoGeometry.Erlangen.ThompsonSymmetricConeMetric`. The inverse square root is
computed by the symmetric spectral decomposition, with Cholesky used to check
positive-definiteness. Both inputs must be symmetric positive definite. This is
the finite-dimensional SPD-cone model, not an implementation for every
abstract proper cone; floating-point eigenvalues are numerical outputs, not
Lean proof terms.
"""
function hilbert_distance(A::AbstractMatrix{<:Real}, B::AbstractMatrix{<:Real};
                          symmetry_tol=nothing)
    size(A, 1) == size(A, 2) || throw(DimensionMismatch("A must be square"))
    size(B, 1) == size(B, 2) || throw(DimensionMismatch("B must be square"))
    size(A) == size(B) || throw(DimensionMismatch("A and B must have the same size"))
    isempty(A) && throw(ArgumentError("matrices must have positive dimension"))

    T = promote_type(float(eltype(A)), float(eltype(B)))
    X = Matrix{T}(A)
    Y = Matrix{T}(B)
    tol = isnothing(symmetry_tol) ? sqrt(eps(T)) : convert(T, symmetry_tol)
    tol >= zero(T) || throw(ArgumentError("symmetry_tol must be nonnegative"))
    isapprox(X, transpose(X); atol=tol, rtol=tol) ||
        throw(ArgumentError("A must be symmetric"))
    isapprox(Y, transpose(Y); atol=tol, rtol=tol) ||
        throw(ArgumentError("B must be symmetric"))

    # Cholesky checks positive-definiteness. Symmetric averaging removes only
    # the roundoff skew accepted by the explicit input symmetry tolerance.
    Xs = Symmetric((X + transpose(X)) / 2)
    Ys = Symmetric((Y + transpose(Y)) / 2)
    cholesky(Xs; check=true)
    cholesky(Ys; check=true)

    # Match Lean's normalized symmetric matrix B⁻¹/² A B⁻¹/² directly.
    F = eigen(Ys)
    B_inv_sqrt = F.vectors * Diagonal(inv.(sqrt.(F.values))) * transpose(F.vectors)
    C = B_inv_sqrt * Matrix(Xs) * B_inv_sqrt
    C = Symmetric((C + transpose(C)) / 2)
    λ = eigvals(C)
    λmin, λmax = extrema(λ)
    λmin > zero(T) || throw(DomainError(λmin, "generalized eigenvalues must be positive"))
    return log(λmax / λmin)
end

end # module PositiveDefiniteHilbertMetric

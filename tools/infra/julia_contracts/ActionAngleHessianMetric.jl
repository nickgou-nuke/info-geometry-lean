# SPDX-License-Identifier: Apache-2.0
"""
    ActionAngleHessianMetric

Finite-dimensional numerical realization of the action–angle quadratic form
`g((x, θ), (y, φ)) = x'G y + θ'G⁻¹φ` for a real symmetric positive-definite
matrix `G`.  Cholesky solves are used for the dual block; no eigendecomposition
or explicit matrix inverse is used in the bilinear evaluation.
"""
module ActionAngleHessianMetric

using LinearAlgebra

export action_angle_form, action_angle_metric_matrix,
       homogeneous_closed_one_form_primitive, polynomial_hessian_potential,
       polynomial_derivative, ExactPolynomial

const ExactPolynomial = Dict{Tuple{Vararg{Int}}, Rational{BigInt}}

_exact_rational(x::Rational) = big(numerator(x)) // big(denominator(x))
_exact_rational(x::Integer) = big(x) // big(1)

function _add_term!(p::ExactPolynomial, exponent::Tuple{Vararg{Int}}, coefficient::Rational{BigInt})
    iszero(coefficient) && return p
    value = get(p, exponent, big(0) // big(1)) + coefficient
    iszero(value) ? delete!(p, exponent) : (p[exponent] = value)
    return p
end

function _check_polynomial_dimensions(polynomials, dimension::Int)
    for p in polynomials, exponent in keys(p)
        length(exponent) == dimension ||
            throw(DimensionMismatch("polynomial exponent length must match the variable count"))
        all(value -> value >= 0, exponent) ||
            throw(ArgumentError("polynomial exponents must be nonnegative"))
    end
    return nothing
end

function _polynomial_equal(a::ExactPolynomial, b::ExactPolynomial)
    return all(get(a, e, big(0) // big(1)) == get(b, e, big(0) // big(1))
               for e in union(keys(a), keys(b)))
end

"""
    polynomial_derivative(p, variable)

Formal derivative of a sparse exact polynomial. Exponents are tuples and
`variable` is a one-based coordinate index.
"""
function polynomial_derivative(p::ExactPolynomial, variable::Integer)
    isempty(p) && return ExactPolynomial()
    dimension = length(first(keys(p)))
    1 <= variable <= dimension || throw(BoundsError(1:dimension, variable))
    all(length(exponent) == dimension for exponent in keys(p)) ||
        throw(DimensionMismatch("all polynomial exponent tuples must have equal length"))
    all(all(value -> value >= 0, exponent) for exponent in keys(p)) ||
        throw(ArgumentError("polynomial exponents must be nonnegative"))
    result = ExactPolynomial()
    for (exponent, coefficient) in p
        power = exponent[variable]
        power == 0 && continue
        reduced = collect(exponent)
        reduced[variable] -= 1
        _add_term!(result, Tuple(reduced), coefficient * power)
    end
    return result
end

function _variable_multiply(p::ExactPolynomial, variable::Int)
    result = ExactPolynomial()
    for (exponent, coefficient) in p
        raised = collect(exponent)
        raised[variable] += 1
        _add_term!(result, Tuple(raised), coefficient)
    end
    return result
end

function _polynomial_add!(target::ExactPolynomial, source::ExactPolynomial)
    for (exponent, coefficient) in source
        _add_term!(target, exponent, coefficient)
    end
    return target
end

function _is_homogeneous(p::ExactPolynomial, degree::Int)
    return all(sum(exponent) == degree for exponent in keys(p))
end

"""
    homogeneous_closed_one_form_primitive(coefficients, degree)

Construct the exact homogeneous polynomial primitive
`(degree + 1)⁻¹ Σᵢ xᵢ Fᵢ` of a closed homogeneous polynomial one-form.
Coefficients are sparse exact rational polynomials; closedness and common
homogeneous degree are checked before construction.
"""
function homogeneous_closed_one_form_primitive(coefficients::AbstractVector, degree::Integer)
    degree >= 0 || throw(ArgumentError("homogeneous degree must be nonnegative"))
    dimension = length(coefficients)
    dimension > 0 || throw(ArgumentError("the coordinate dimension must be positive"))
    all(p -> p isa ExactPolynomial, coefficients) ||
        throw(ArgumentError("coefficients must be exact sparse rational polynomials"))
    _check_polynomial_dimensions(coefficients, dimension)
    all(p -> _is_homogeneous(p, degree), coefficients) ||
        throw(ArgumentError("all one-form coefficients must be homogeneous of the requested degree"))
    for i in 1:dimension, j in 1:dimension
        _polynomial_equal(polynomial_derivative(coefficients[i], j),
                          polynomial_derivative(coefficients[j], i)) ||
            throw(ArgumentError("the polynomial one-form is not closed"))
    end

    numerator = ExactPolynomial()
    for i in 1:dimension
        _polynomial_add!(numerator, _variable_multiply(coefficients[i], i))
    end
    scale = big(1) // big(degree + 1)
    return ExactPolynomial(e => scale * c for (e, c) in numerator)
end

"""
    polynomial_hessian_potential(G, degree)

Construct an exact polynomial potential for a symmetric, closed matrix of
homogeneous polynomial entries. This is the finite-dimensional coefficient
counterpart of `polynomialHessianEntry_eq_of_closed_homogeneous` in Lean.
"""
function polynomial_hessian_potential(G::AbstractMatrix, degree::Integer)
    n, m = size(G)
    n == m || throw(DimensionMismatch("polynomial Hessian must be square"))
    n > 0 || throw(ArgumentError("the coordinate dimension must be positive"))
    entries = map(p -> ExactPolynomial(e => _exact_rational(c) for (e, c) in p), G)
    _check_polynomial_dimensions(entries, n)
    all(i == j || _polynomial_equal(entries[i, j], entries[j, i])
        for i in 1:n, j in 1:n) ||
        throw(ArgumentError("polynomial Hessian entries must be symmetric"))
    all(p -> _is_homogeneous(p, degree), entries) ||
        throw(ArgumentError("all Hessian entries must have the requested homogeneous degree"))
    for i in 1:n, j in 1:n, k in 1:n
        _polynomial_equal(polynomial_derivative(entries[i, j], k),
                          polynomial_derivative(entries[i, k], j)) ||
            throw(ArgumentError("polynomial Hessian tensor fails the closedness identities"))
    end

    first_primitives = ExactPolynomial[
        homogeneous_closed_one_form_primitive(collect(entries[i, :]), degree)
        for i in 1:n
    ]
    return homogeneous_closed_one_form_primitive(first_primitives, degree + 1)
end

function _factor(G::AbstractMatrix{<:Real})
    n, m = size(G)
    n == m || throw(DimensionMismatch("Hessian matrix must be square"))
    H = Matrix{Float64}(G)
    isapprox(H, transpose(H); rtol=1e-12, atol=1e-14) ||
        throw(ArgumentError("Hessian matrix must be symmetric"))
    return cholesky(Symmetric(H); check=true)
end

"""
    action_angle_form(G, x, θ, y, φ)

Evaluate the bilinear action–angle form using a Cholesky solve for `G⁻¹φ`.
"""
function action_angle_form(G::AbstractMatrix{<:Real}, x::AbstractVector{<:Real},
                           θ::AbstractVector{<:Real}, y::AbstractVector{<:Real},
                           φ::AbstractVector{<:Real})
    n = size(G, 1)
    all(length(v) == n for v in (x, θ, y, φ)) ||
        throw(DimensionMismatch("all coordinate vectors must match the Hessian dimension"))
    F = _factor(G)
    return dot(x, G * y) + dot(θ, F \ φ)
end

"""
    action_angle_metric_matrix(G)

Return the block matrix `diag(G, G⁻¹)` using a Cholesky solve.  This is a
floating-point realization; exact positive definiteness is proved separately
for the corresponding finite-dimensional form in Lean.
"""
function action_angle_metric_matrix(G::AbstractMatrix{<:Real})
    F = _factor(G)
    n = size(G, 1)
    Z = zeros(Float64, n, n)
    Gf = Matrix{Float64}(G)
    Gdual = F \ Matrix{Float64}(I, n, n)
    return [Gf Z; Z Gdual]
end

end # module

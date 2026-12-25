# SPDX-License-Identifier: Apache-2.0
"""
    QuasiModularDrazin

Exact rational experiments for the polynomial Ramanujan derivations and
first-order square-zero transformations formalized in
`InfoGeometry.PureMath.OperatorQuasiModularDerivations` and the Drazin
specializations in `InfoGeometry.Algebraic.DrazinQuasiModularResolvent`. The
sparse polynomial type is an executable representation of `ℚ[E₂,E₄,E₆]`;
matrix residuals are finite numerical witnesses, not theorem certificates.
"""
module QuasiModularDrazin

using LinearAlgebra

export QMP, e2, e4, e6, ramanujan_D, weight_W, anomaly_delta, serre_theta,
       commutator, sl2_residuals, serre_anomaly_residual, serre_weight_residual,
       DualTangent, dual_mobius, derivative_anomaly,
       noncommutative_inverse_report, drazin_radical_resolvent_report,
       drazin_radical_mobius_report, drazin_polynomial_tangent_report,
       drazin_mobius_polynomial_tangent_report,
       commuting_square_zero_mobius_report,
       drazin_operator_mobius_remainder_report,
       noncommutative_polynomial_difference_report,
       twisted_inner_cocycle_report,
       drazin_resolvent_twisted_cocycle_report,
       bimodule_covariance_composition_report,
       siegel_interior_drazin_report, evaluate, directional_derivative,
       dual_evaluate, polynomial_dual_taylor_report,
       ramanujan_vector_field, ramanujan_vector_field_report

const Rat = Rational{BigInt}
_rat(x::Integer) = BigInt(x) // BigInt(1)
_rat(x::Rational) = BigInt(numerator(x)) // BigInt(denominator(x))

"Sparse exact polynomial in three variables, with rational coefficients."
struct QMP
    terms::Dict{NTuple{3,Int},Rat}
    function QMP(terms::Dict{NTuple{3,Int},Rat})
        clean = filter(p -> !iszero(last(p)), terms)
        new(clean)
    end
end

QMP() = QMP(Dict{NTuple{3,Int},Rat}())
QMP(x::Integer) = iszero(x) ? QMP() : QMP(Dict((0,0,0) => _rat(x)))
QMP(x::Rat) = iszero(x) ? QMP() : QMP(Dict((0,0,0) => x))
_monomial(exp::NTuple{3,Int}) = QMP(Dict(exp => _rat(1)))

const e2 = _monomial((1,0,0))
const e4 = _monomial((0,1,0))
const e6 = _monomial((0,0,1))

function Base.:+(a::QMP, b::QMP)
    d = copy(a.terms)
    for (m,c) in b.terms
        d[m] = get(d,m,_rat(0)) + c
    end
    QMP(d)
end
Base.:-(a::QMP) = QMP(Dict(m => -c for (m,c) in a.terms))
Base.:-(a::QMP,b::QMP) = a + (-b)
function Base.:*(a::QMP,b::QMP)
    d = Dict{NTuple{3,Int},Rat}()
    for (m,x) in a.terms, (n,y) in b.terms
        p = ntuple(i -> m[i] + n[i], 3)
        d[p] = get(d,p,_rat(0)) + x*y
    end
    QMP(d)
end
Base.:*(a::Rat,b::QMP) = QMP(Dict(m => a*c for (m,c) in b.terms))
Base.:*(a::QMP,b::Rat) = b*a
Base.:*(a::Integer,b::QMP) = _rat(a)*b
Base.:*(a::QMP,b::Integer) = b*a
Base.:^(p::QMP,n::Integer) = n < 0 ? throw(DomainError(n,"polynomial exponent must be nonnegative")) : foldl(*, Iterators.repeated(p,n); init=QMP(1))
Base.:(==)(a::QMP,b::QMP) = a.terms == b.terms
Base.iszero(p::QMP) = isempty(p.terms)

function _partial(p::QMP,j::Int)
    d = Dict{NTuple{3,Int},Rat}()
    for (m,c) in p.terms
        m[j] == 0 && continue
        n = ntuple(i -> i == j ? m[i]-1 : m[i], 3)
        d[n] = get(d,n,_rat(0)) + c*m[j]
    end
    QMP(d)
end

"Ramanujan derivation on ℚ[E₂,E₄,E₆]."
function ramanujan_D(p::QMP)
    de2 = _rat(1//12) * (e2^2 - e4)
    de4 = _rat(1//3) * (e2*e4 - e6)
    de6 = _rat(1//2) * (e2*e6 - e4^2)
    _partial(p,1)*de2 + _partial(p,2)*de4 + _partial(p,3)*de6
end

"Euler grading derivation with weights (2,4,6)."
weight_W(p::QMP) = 2*e2*_partial(p,1) + 4*e4*_partial(p,2) + 6*e6*_partial(p,3)

"Depth-lowering derivation δ = 12∂/∂E₂."
anomaly_delta(p::QMP) = 12*_partial(p,1)

commutator(D1,D2,p) = D1(D2(p)) - D2(D1(p))
serre_theta(k::Integer,p::QMP) = ramanujan_D(p) - _rat(k//12)*(e2*p)

function sl2_residuals(p::QMP)
    D, W, δ = ramanujan_D, weight_W, anomaly_delta
    return (
        weight_ramanujan = commutator(W,D,p) - 2*D(p),
        weight_anomaly = commutator(W,δ,p) + 2*δ(p),
        anomaly_ramanujan = commutator(δ,D,p) - W(p),
    )
end

"Residual δ(θₖf) for an E₂-free homogeneous polynomial of weight k."
serre_anomaly_residual(k::Integer,p::QMP) = anomaly_delta(serre_theta(k,p))

"Residual W(θₖf) - (k+2)θₖf for an E₂-free homogeneous polynomial of weight k."
serre_weight_residual(k::Integer,p::QMP) = weight_W(serre_theta(k,p)) - (k+2)*serre_theta(k,p)

"""A first-order value in a commutative square-zero extension."""
struct DualTangent{T}
    value::T
    tangent::T
end
Base.:(==)(x::DualTangent,y::DualTangent) = x.value == y.value && x.tangent == y.tangent
Base.:+(x::DualTangent,y::DualTangent) = DualTangent(x.value+y.value,x.tangent+y.tangent)
Base.:*(x::DualTangent,y::DualTangent) =
    DualTangent(x.value*y.value,x.value*y.tangent+y.value*x.tangent)
function Base.inv(x::DualTangent)
    iszero(x.value) && throw(DivideError())
    DualTangent(inv(x.value),-x.tangent/x.value^2)
end
Base.:^(x::DualTangent,n::Integer) = n < 0 ? inv(x^(-n)) : foldl(*,Iterators.repeated(x,n);init=DualTangent(one(x.value),zero(x.value)))

"Evaluate a sparse three-variable polynomial at an exact 3-tuple."
function evaluate(p::QMP, x::NTuple{3})
    total = _rat(0)
    for (powers, coefficient) in p.terms
        term = coefficient
        for j in 1:3
            term *= x[j]^powers[j]
        end
        total += term
    end
    total
end

"Directional derivative from the three formal partial derivatives."
function directional_derivative(p::QMP, x::NTuple{3}, dx::NTuple{3})
    sum(dx[j] * evaluate(_partial(p, j), x) for j in 1:3; init=_rat(0))
end

"Evaluate a polynomial in the commutative square-zero extension with ε² = 0."
function dual_evaluate(p::QMP, x::NTuple{3}, dx::NTuple{3})
    total = DualTangent(_rat(0), _rat(0))
    for (powers, coefficient) in p.terms
        term = DualTangent(coefficient, _rat(0))
        for j in 1:3
            term *= DualTangent(x[j], dx[j])^powers[j]
        end
        total += term
    end
    total
end

"""
    polynomial_dual_taylor_report(p, x, dx)

Compare exact dual-number evaluation of a sparse polynomial with its value and
the contraction of its three partial derivatives. Rational inputs make these
residuals exact; this is the Julia counterpart of
`dual_eval_polynomial_eq_directional_taylor`.
"""
function polynomial_dual_taylor_report(p::QMP, x::NTuple{3}, dx::NTuple{3})
    lifted = dual_evaluate(p, x, dx)
    expected = DualTangent(evaluate(p, x), directional_derivative(p, x, dx))
    return (
        value_residual = lifted.value - expected.value,
        directional_residual = lifted.tangent - expected.tangent,
        exact_identity = lifted == expected,
    )
end

"""Values of the Ramanujan polynomial vector field at `(E₂,E₄,E₆)=x`."""
function ramanujan_vector_field(x::NTuple{3})
    generators = (e2, e4, e6)
    ntuple(j -> evaluate(ramanujan_D(generators[j]), x), 3)
end

"""
    ramanujan_vector_field_report(p, x)

Compare evaluation of the algebraic derivation `D(p)` with the directional
derivative along its generator values, and compare the same value with the
dual-number tangent coefficient. All arithmetic is exact over `ℚ` when `x`
has rational entries. This is the executable counterpart of
`ramanujan_eval_eq_directional_derivative` and `dual_eval_ramanujan_tangent`.
"""
function ramanujan_vector_field_report(p::QMP, x::NTuple{3})
    vector = ramanujan_vector_field(x)
    derivation_value = evaluate(ramanujan_D(p), x)
    directional_value = directional_derivative(p, x, vector)
    lifted = dual_evaluate(p, x, vector)
    return (
        derivation_residual = derivation_value - directional_value,
        dual_tangent_residual = lifted.tangent - derivation_value,
        exact_identity = iszero(derivation_value - directional_value) &&
                         iszero(lifted.tangent - derivation_value),
    )
end

"Möbius action on a first-order dual tangent; determinant must be one."
function dual_mobius(a,b,c,d,z)
    isone(a*d-b*c) || throw(ArgumentError("determinant must equal one"))
    (DualTangent(a*z+b,a) * inv(DualTangent(c*z+d,c)))
end

"Weight-k derivative anomaly; all inputs may be exact rationals."
function derivative_anomaly(k::Integer,a,b,c,d,z,f,fp)
    A = c*z + d
    A^(k+2)*fp + k*c*A^(k+1)*f
end

"""
    noncommutative_inverse_report()

Give a concrete square-zero matrix perturbation for which the first-order
truncation is not exact, together with the exact resolvent remainder identity.
"""
function noncommutative_inverse_report()
    A = [1.0 0.0; 1.0 1.0]
    U = inv(A)
    N = [0.0 1.0; 0.0 0.0]
    K = 2N
    V = inv(A+K)
    truncated = U-U*K*U
    remainder = U-U*K*U+U*K*U*K*V
    return (
        square_zero_residual = norm(N*N),
        truncated_inverse_residual = norm(V-truncated),
        exact_remainder_residual = norm(V-remainder),
    )
end

"""
    drazin_radical_resolvent_report(M, M_D, c, d)

Compute a finite-dimensional residual certificate for the identity proved in
`InfoGeometry.Algebraic.DrazinQuasiModularResolvent`. The supplied matrices
must satisfy the index-at-most-two Drazin equations; the core denominator and
its radical perturbation must both be invertible. Exact rational inputs keep
all returned residuals exact. Floating-point inputs produce diagnostics only.
"""
function drazin_radical_resolvent_report(M::AbstractMatrix, M_D::AbstractMatrix,
                                        c::Number, d::Number)
    size(M, 1) == size(M, 2) || throw(DimensionMismatch("M must be square"))
    size(M_D) == size(M) || throw(DimensionMismatch("M_D must match M"))
    T = promote_type(eltype(M), eltype(M_D), typeof(c), typeof(d))
    Aop, Dop = Matrix{T}(M), Matrix{T}(M_D)
    n = size(Aop, 1)
    Id = Matrix{T}(I, n, n)
    P = Aop * Dop
    Q = Id - P
    Mcore = Aop * P
    Nrad = Aop * Q
    core_denominator = c * Mcore + d * Id
    radical_perturbation = c * Nrad
    U = inv(core_denominator)
    V = inv(core_denominator + radical_perturbation)
    truncation = U - U * radical_perturbation * U
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        drazin_comm = maxabs(Aop * Dop - Dop * Aop),
        drazin_reflexive = maxabs(Dop * Aop * Dop - Dop),
        drazin_index2 = maxabs(Aop * Aop * (Id - Aop * Dop)),
        core_projector_idempotent = maxabs(P * P - P),
        core_radical_decomposition = maxabs(Aop - (Mcore + Nrad)),
        core_radical_left = maxabs(Mcore * Nrad),
        core_radical_right = maxabs(Nrad * Mcore),
        radical_square = maxabs(Nrad * Nrad),
        denominator_inverse_left = maxabs(U * core_denominator - Id),
        denominator_inverse_right = maxabs(core_denominator * U - Id),
        perturbed_inverse_left = maxabs((core_denominator + radical_perturbation) * V - Id),
        exact_radical_truncation = maxabs(V - truncation),
    )
end

"""
    drazin_radical_mobius_report(M, M_D, a, b, c, d)

Evaluate the finite-dimensional endomorphism identity proved by
`drazin_radical_mobius_tangent`. Inputs must satisfy the index-at-most-two
Drazin equations, `a*d-b*c == 1`, and both denominators must be invertible.
Returns residuals for the truncated inverse and the radical coefficient
`d^(-2)`. Exact rational inputs give exact residuals; floating-point inputs
are numerical diagnostics only.
"""
function drazin_radical_mobius_report(M::AbstractMatrix, M_D::AbstractMatrix,
                                     a::Number, b::Number, c::Number, d::Number)
    size(M, 1) == size(M, 2) || throw(DimensionMismatch("M must be square"))
    size(M_D) == size(M) || throw(DimensionMismatch("M_D must match M"))
    a*d - b*c == one(a*d - b*c) ||
        throw(ArgumentError("Möbius coefficients must satisfy a*d-b*c == 1"))
    T = promote_type(eltype(M), eltype(M_D), typeof(a), typeof(b), typeof(c), typeof(d))
    Aop, Dop = Matrix{T}(M), Matrix{T}(M_D)
    aa, bb, cc, dd = T(a), T(b), T(c), T(d)
    n = size(Aop, 1)
    Id = Matrix{T}(I, n, n)
    P = Aop * Dop
    Mcore = Aop * P
    Nrad = Aop * (Id - P)
    core_denominator = cc * Mcore + dd * Id
    core_inverse = inv(core_denominator)
    full_denominator = core_denominator + cc * Nrad
    full_inverse = inv(full_denominator)
    first_order_inverse = core_inverse - core_inverse * (cc * Nrad) * core_inverse
    lhs = (aa * Aop + bb * Id) * first_order_inverse
    rhs = (aa * Mcore + bb * Id) * core_inverse + inv(dd)^2 * Nrad
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        drazin_comm = maxabs(Aop * Dop - Dop * Aop),
        drazin_reflexive = maxabs(Dop * Aop * Dop - Dop),
        drazin_index2 = maxabs(Aop * Aop * (Id - Aop * Dop)),
        radical_square = maxabs(Nrad * Nrad),
        full_inverse_truncation = maxabs(full_inverse - first_order_inverse),
        mobius_tangent_identity = maxabs(lhs - rhs),
    )
end

"""
    commuting_square_zero_mobius_report(Z, N, a, b, c, d)

Compute exact residuals for the associative-algebra identity formalized by
`commuting_square_zero_mobius_tangent`. The inputs are finite square matrices;
the report records, rather than assumes away, `ZN = NZ`, `N² = 0`, and
`a*d-b*c = 1`. For exact rational matrices and coefficients, zero residuals
are exact finite-dimensional evidence. Floating-point residuals are diagnostics.
"""
function commuting_square_zero_mobius_report(
    Z::AbstractMatrix, N::AbstractMatrix,
    a::Number, b::Number, c::Number, d::Number)
    size(Z, 1) == size(Z, 2) || throw(DimensionMismatch("Z must be square"))
    size(N) == size(Z) || throw(DimensionMismatch("N must match Z"))
    T = promote_type(eltype(Z), eltype(N), typeof(a), typeof(b), typeof(c), typeof(d))
    Zop, Nop = Matrix{T}(Z), Matrix{T}(N)
    aa, bb, cc, dd = T(a), T(b), T(c), T(d)
    Id = Matrix{T}(I, size(Zop, 1), size(Zop, 1))
    denominator = cc * Zop + dd * Id
    U = inv(denominator)
    perturbed_denominator = denominator + cc * Nop
    V = inv(perturbed_denominator)
    truncated_inverse = U - U * (cc * Nop) * U
    lhs = (aa * (Zop + Nop) + bb * Id) * truncated_inverse
    rhs = (aa * Zop + bb * Id) * U + U * U * Nop
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        commutation = maxabs(Zop * Nop - Nop * Zop),
        square_zero = maxabs(Nop * Nop),
        determinant = abs(aa * dd - bb * cc - one(T)),
        denominator_inverse_left = maxabs(U * denominator - Id),
        denominator_inverse_right = maxabs(denominator * U - Id),
        exact_inverse_truncation = maxabs(V - truncated_inverse),
        mobius_tangent_identity = maxabs(lhs - rhs),
    )
end

"""
    drazin_operator_mobius_remainder_report(M, M_D, a, b, c, d)

Evaluate the exact noncommutative Drazin/Möbius remainder identity for square
matrix coefficients `a,b,c,d`. With `Z = M*(M*M_D)` and `N = M*(I-M*M_D)`,
the report checks

    (a*M+b) * inv(c*M+d)
      = (a*Z+b)U + a*N*U - (a*Z+b)U*K*U - a*N*U*K*U
        + ((a*Z+b)+a*N)U*K*U*K*V,

where `U = inv(c*Z+d)`, `K = c*N`, and `V = inv(c*M+d)`.
The correction term is retained: `N^2 == 0` does not imply `K*U*K == 0`
when coefficients and operators do not commute. This routine checks finite
matrix residuals only; the coefficient matrices are not asserted to satisfy
any symplectic-group relations. Exact rational inputs give exact residuals.
"""
function drazin_operator_mobius_remainder_report(
    M::AbstractMatrix, M_D::AbstractMatrix,
    a::AbstractMatrix, b::AbstractMatrix, c::AbstractMatrix, d::AbstractMatrix)
    size(M, 1) == size(M, 2) || throw(DimensionMismatch("M must be square"))
    size(M_D) == size(M) || throw(DimensionMismatch("M_D must match M"))
    all(size(X) == size(M) for X in (a, b, c, d)) ||
        throw(DimensionMismatch("all coefficient matrices must match M"))
    T = promote_type(eltype(M), eltype(M_D), eltype(a), eltype(b), eltype(c), eltype(d))
    Aop, Dop = Matrix{T}(M), Matrix{T}(M_D)
    aa, bb, cc, dd = Matrix{T}(a), Matrix{T}(b), Matrix{T}(c), Matrix{T}(d)
    n = size(Aop, 1)
    Id = Matrix{T}(I, n, n)
    P = Aop * Dop
    Z = Aop * P
    N = Aop * (Id - P)
    K = cc * N
    core_denominator = cc * Z + dd
    full_denominator = cc * Aop + dd
    U = inv(core_denominator)
    V = inv(full_denominator)
    B = aa * Z + bb
    R = aa * N
    lhs = (aa * Aop + bb) * V
    rhs = B * U + R * U - B * U * K * U - R * U * K * U +
          (B + R) * U * K * U * K * V
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        drazin_comm = maxabs(Aop * Dop - Dop * Aop),
        drazin_reflexive = maxabs(Dop * Aop * Dop - Dop),
        drazin_index2 = maxabs(Aop * Aop * (Id - Aop * Dop)),
        radical_square = maxabs(N * N),
        core_denominator_inverse = maxabs(U * core_denominator - Id),
        full_denominator_inverse = maxabs(full_denominator * V - Id),
        quadratic_remainder = maxabs(U * K * U * K * V),
        operator_mobius_remainder_identity = maxabs(lhs - rhs),
    )
end

function _matrix_polynomial_eval(coefficients::AbstractVector, X::AbstractMatrix)
    n = size(X, 1)
    T = promote_type(eltype(coefficients), eltype(X))
    Id = Matrix{T}(I, n, n)
    value = zeros(T, n, n)
    for coefficient in Iterators.reverse(coefficients)
        value = value * X + T(coefficient) * Id
    end
    return value
end

function _matrix_power_divided_difference(x::AbstractMatrix, y::AbstractMatrix, n::Int)
    n >= 0 || throw(DomainError(n, "polynomial exponent must be nonnegative"))
    size(x) == size(y) || throw(DimensionMismatch("base matrices must have matching sizes"))
    size(x, 1) == size(x, 2) || throw(DimensionMismatch("base matrices must be square"))
    T = promote_type(eltype(x), eltype(y))
    X, Y = Matrix{T}(x), Matrix{T}(y)
    dd = zeros(T, size(X))
    for k in 0:(n-1)
        dd = dd * Y + X^k * (X - Y)
    end
    return dd
end

function _matrix_power_directional_derivative(x::AbstractMatrix, N::AbstractMatrix, n::Int)
    n >= 0 || throw(DomainError(n, "polynomial exponent must be nonnegative"))
    size(x) == size(N) || throw(DimensionMismatch("base and increment must match"))
    size(x, 1) == size(x, 2) || throw(DimensionMismatch("base matrix must be square"))
    T = promote_type(eltype(x), eltype(N))
    X, Δ = Matrix{T}(x), Matrix{T}(N)
    derivative = zeros(T, size(X))
    for k in 0:(n-1)
        derivative = derivative * X + X^k * Δ
    end
    return derivative
end

"""
    noncommutative_polynomial_difference_report(coefficients, x, N)

Check the exact ordered finite-difference expansion of `p(x+N)-p(x)` for
matrix coefficients representing a scalar-coefficient polynomial in
ascending degree order. The recurrence retains noncommuting words; square-zero
`N` does not authorize replacing this difference by `p'(x)N`.
Rational inputs are checked exactly, while floating-point inputs give residuals.
"""
function noncommutative_polynomial_difference_report(
    coefficients::AbstractVector, x::AbstractMatrix, N::AbstractMatrix)
    size(x) == size(N) || throw(DimensionMismatch("base and increment must match"))
    size(x, 1) == size(x, 2) || throw(DimensionMismatch("base matrix must be square"))
    T = isempty(coefficients) ? promote_type(eltype(x), eltype(N)) :
        promote_type(eltype(coefficients), eltype(x), eltype(N))
    X, Δ = Matrix{T}(x), Matrix{T}(N)
    coeffs = T.(coefficients)
    Y = X + Δ
    lhs = _matrix_polynomial_eval(coeffs, Y) - _matrix_polynomial_eval(coeffs, X)
    rhs = zeros(T, size(X))
    tangent = zeros(T, size(X))
    for n in eachindex(coeffs)
        degree = n - 1
        rhs += coeffs[n] * _matrix_power_divided_difference(Y, X, degree)
        tangent += coeffs[n] * _matrix_power_directional_derivative(X, Δ, degree)
    end
    derivative_coefficients = T[T(i) * coeffs[i+1] for i in 1:(length(coeffs)-1)]
    naive = _matrix_polynomial_eval(derivative_coefficients, X) * Δ
    maxabs(A) = maximum(abs, A; init=zero(real(zero(T))))
    separated_word_residual = zero(real(zero(T)))
    maxdegree = max(length(coeffs) - 1, 0)
    for i in 0:maxdegree, j in 0:maxdegree
        separated_word_residual = max(separated_word_residual, maxabs(X^i * Δ * X^j * Δ))
    end
    return (
        increment_square = maxabs(Δ * Δ),
        exact_divided_difference = maxabs(lhs - rhs),
        ordered_first_variation = maxabs(lhs - tangent),
        separated_two_increment_words = separated_word_residual,
        base_increment_commutator = maxabs(X * Δ - Δ * X),
        naive_first_order_difference = maxabs(lhs - naive),
    )
end

"""
    twisted_inner_cocycle_report(u, v, N, x, y, m)

Check the Hochschild 1-cocycle identity for `f(z) = u*[N,z]*v` in the
`(u,v)`-conjugated bimodule, whose actions are
`x ⋅ m = u*x*inv(u)*m` and `m ⋅ y = m*inv(v)*y*v`. All matrices must be
square, equally sized, and `u` and `v` invertible. Exact rational inputs give
exact residuals. The ordinary Hochschild differential residual is also
returned to distinguish the twisted cocycle from an ordinary derivation.
"""
function twisted_inner_cocycle_report(u::AbstractMatrix, v::AbstractMatrix,
                                      N::AbstractMatrix, x::AbstractMatrix,
                                      y::AbstractMatrix, m::AbstractMatrix)
    size(u, 1) == size(u, 2) || throw(DimensionMismatch("u must be square"))
    all(size(A) == size(u) for A in (v, N, x, y, m)) ||
        throw(DimensionMismatch("all matrices must have matching sizes"))
    T = promote_type(eltype(u), eltype(v), eltype(N), eltype(x), eltype(y), eltype(m))
    U, V, Δ, X, Y, M = map(A -> Matrix{T}(A), (u, v, N, x, y, m))
    Uinv, Vinv = inv(U), inv(V)
    left(x, m) = U * x * Uinv * m
    right(m, y) = m * Vinv * y * V
    f(z) = U * (Δ * z - z * Δ) * V
    maxabs(A) = maximum(abs, A; init=zero(real(zero(T))))
    return (
        left_action_product = maxabs(left(X * Y, M) - left(X, left(Y, M))),
        right_action_product = maxabs(right(right(M, X), Y) - right(M, X * Y)),
        left_right_commutation = maxabs(left(X, right(M, Y)) - right(left(X, M), Y)),
        twisted_hochschild_d1 = maxabs(left(X, f(Y)) - f(X * Y) + right(f(X), Y)),
        ordinary_hochschild_d1 = maxabs(X * f(Y) - f(X * Y) + f(X) * Y),
    )
end

"""
    drazin_resolvent_twisted_cocycle_report(M, M_D, c, d, x, y, m)

Form the core and radical from a supplied index-at-most-two Drazin pair, take
`U = inv(c*M_core + d*I)`, and evaluate the twisted Hochschild cocycle for
`f(z) = U*(c*I)*[N_rad,z]*U`. This is an exact rational finite-matrix
experiment when all inputs are rational; nonzero `c` and invertibility of the
core denominator are required to define the two conjugation units.
"""
function drazin_resolvent_twisted_cocycle_report(
    M::AbstractMatrix, M_D::AbstractMatrix, c::Number, d::Number,
    x::AbstractMatrix, y::AbstractMatrix, m::AbstractMatrix)
    size(M, 1) == size(M, 2) || throw(DimensionMismatch("M must be square"))
    size(M_D) == size(M) || throw(DimensionMismatch("M_D must match M"))
    all(size(A) == size(M) for A in (x, y, m)) ||
        throw(DimensionMismatch("x, y, and m must match the Drazin carrier size"))
    iszero(c) && throw(ArgumentError("c must be nonzero for the left conjugation unit"))
    T = promote_type(eltype(M), eltype(M_D), typeof(c), typeof(d),
                     eltype(x), eltype(y), eltype(m))
    Aop, Dop = Matrix{T}(M), Matrix{T}(M_D)
    X, Y, Mmod = Matrix{T}(x), Matrix{T}(y), Matrix{T}(m)
    cc, dd = T(c), T(d)
    n = size(Aop, 1)
    Id = Matrix{T}(I, n, n)
    P = Aop * Dop
    Q = Id - P
    Mcore = Aop * P
    Nrad = Aop * Q
    core_denominator = cc * Mcore + dd * Id
    U = inv(core_denominator)
    cocycle = twisted_inner_cocycle_report(U * (cc * Id), U, Nrad, X, Y, Mmod)
    maxabs(A) = maximum(abs, A; init=zero(real(zero(T))))
    return merge((
        drazin_comm = maxabs(Aop * Dop - Dop * Aop),
        drazin_reflexive = maxabs(Dop * Aop * Dop - Dop),
        drazin_index2 = maxabs(Aop * Aop * Q),
        radical_square = maxabs(Nrad * Nrad),
        core_denominator_inverse_left = maxabs(U * core_denominator - Id),
        core_denominator_inverse_right = maxabs(core_denominator * U - Id),
    ), cocycle)
end

"""
    drazin_polynomial_tangent_report(M, M_D, coefficients)

Check the exact polynomial identity `p(M) = p(M_core) + p'(M_core)N_rad`
for a supplied index-at-most-two Drazin pair. Coefficients are listed in
ascending degree order, so `coefficients[i+1]` is the coefficient of `x^i`.
Rational matrices and coefficients give exact residuals; floating-point data
give diagnostics only.
"""
function drazin_polynomial_tangent_report(M::AbstractMatrix, M_D::AbstractMatrix,
                                          coefficients::AbstractVector)
    size(M, 1) == size(M, 2) || throw(DimensionMismatch("M must be square"))
    size(M_D) == size(M) || throw(DimensionMismatch("M_D must match M"))
    size(M, 1) == 0 && throw(ArgumentError("the carrier dimension must be positive"))
    T = isempty(coefficients) ? promote_type(eltype(M), eltype(M_D)) :
        promote_type(eltype(M), eltype(M_D), eltype(coefficients))
    Aop, Dop = Matrix{T}(M), Matrix{T}(M_D)
    n = size(Aop, 1)
    Id = Matrix{T}(I, n, n)
    P = Aop * Dop
    Q = Id - P
    Mcore = Aop * P
    Nrad = Aop * Q
    derivative_coefficients = T[T(i) * T(coefficients[i+1]) for i in 1:(length(coefficients)-1)]
    value_at_M = _matrix_polynomial_eval(T.(coefficients), Aop)
    value_at_core = _matrix_polynomial_eval(T.(coefficients), Mcore)
    derivative_at_core = _matrix_polynomial_eval(derivative_coefficients, Mcore)
    first_derivative_coefficient = length(coefficients) >= 2 ?
        T(coefficients[2]) : zero(T)
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        drazin_comm = maxabs(Aop * Dop - Dop * Aop),
        drazin_reflexive = maxabs(Dop * Aop * Dop - Dop),
        drazin_index2 = maxabs(Aop * Aop * Q),
        radical_square = maxabs(Nrad * Nrad),
        polynomial_tangent_identity = maxabs(value_at_M - (value_at_core + derivative_at_core * Nrad)),
        polynomial_first_coefficient_identity = maxabs(value_at_M -
            (value_at_core + first_derivative_coefficient * Nrad)),
    )
end

"""
    drazin_mobius_polynomial_tangent_report(M, M_D, coefficients, a, b, c, d)

Check polynomial evaluation after the canonical Drazin Möbius tangent:
`p(γ(M)) = p(γ(M_core)) + p'(γ(M_core)) * d^(-2) * N_rad`, where
`γ(M) = (a*M+bI) * (c*M+dI)^(-1)` and `a*d-b*c == 1`. This is an exact
rational experiment when all inputs are rational; otherwise residuals are
numerical diagnostics. The matrix pair and inverses must satisfy the stated
Drazin and invertibility conditions.
"""
function drazin_mobius_polynomial_tangent_report(M::AbstractMatrix, M_D::AbstractMatrix,
                                                coefficients::AbstractVector,
                                                a::Number, b::Number, c::Number, d::Number)
    size(M, 1) == size(M, 2) || throw(DimensionMismatch("M must be square"))
    size(M_D) == size(M) || throw(DimensionMismatch("M_D must match M"))
    size(M, 1) == 0 && throw(ArgumentError("the carrier dimension must be positive"))
    iszero(d) && throw(ArgumentError("d must be nonzero"))
    a*d - b*c == one(a*d - b*c) ||
        throw(ArgumentError("Möbius coefficients must satisfy a*d-b*c == 1"))
    T = isempty(coefficients) ? promote_type(eltype(M), eltype(M_D), typeof(a), typeof(b), typeof(c), typeof(d)) :
        promote_type(eltype(M), eltype(M_D), eltype(coefficients), typeof(a), typeof(b), typeof(c), typeof(d))
    Aop, Dop = Matrix{T}(M), Matrix{T}(M_D)
    aa, bb, cc, dd = T(a), T(b), T(c), T(d)
    n = size(Aop, 1)
    Id = Matrix{T}(I, n, n)
    P = Aop * Dop
    Nrad = Aop * (Id - P)
    Mcore = Aop * P
    U = inv(cc * Mcore + dd * Id)
    Ufull_trunc = U - U * (cc * Nrad) * U
    transformed = (aa * Aop + bb * Id) * Ufull_trunc
    transformed_core = (aa * Mcore + bb * Id) * U
    transformed_radical = inv(dd)^2 * Nrad
    value = _matrix_polynomial_eval(T.(coefficients), transformed)
    core_value = _matrix_polynomial_eval(T.(coefficients), transformed_core)
    derivative_coefficients = T[T(i) * T(coefficients[i+1]) for i in 1:(length(coefficients)-1)]
    derivative_value = _matrix_polynomial_eval(derivative_coefficients, transformed_core)
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        drazin_comm = maxabs(Aop * Dop - Dop * Aop),
        drazin_reflexive = maxabs(Dop * Aop * Dop - Dop),
        drazin_index2 = maxabs(Aop * Aop * (Id - P)),
        radical_square = maxabs(Nrad * Nrad),
        transformed_radical_coefficient = maxabs(
            transformed - transformed_core - transformed_radical),
        polynomial_tangent_identity = maxabs(
            value - (core_value + derivative_value * transformed_radical)),
    )
end

"""
    bimodule_covariance_composition_report(u1, u2, F, k_left, k_right)

Check the exact factor ordering for successive two-sided covariance laws in a
finite matrix algebra. The valid composite factors are `u1^k_left*u2^k_left`
and `u2'^k_right*u1'^k_right`; the report also measures the error from
incorrectly collapsing them to powers of the product. Exact rational matrices
give exact residuals. This checks the algebraic composition step, conditional
on the two local covariance identities, rather than claiming modularity of
arbitrary input matrices.
"""
function bimodule_covariance_composition_report(u1::AbstractMatrix, u2::AbstractMatrix,
                                               F::AbstractMatrix,
                                               k_left::Integer, k_right::Integer)
    size(u1, 1) == size(u1, 2) || throw(DimensionMismatch("u1 must be square"))
    size(u2) == size(u1) || throw(DimensionMismatch("u2 must match u1"))
    size(F) == size(u1) || throw(DimensionMismatch("F must match automorphy factors"))
    k_left >= 0 || throw(ArgumentError("left weight must be nonnegative"))
    k_right >= 0 || throw(ArgumentError("right weight must be nonnegative"))
    T = promote_type(eltype(u1), eltype(u2), eltype(F))
    U1, U2, Value = Matrix{T}(u1), Matrix{T}(u2), Matrix{T}(F)
    iszero(det(U1)) && throw(ArgumentError("u1 must be invertible"))
    iszero(det(U2)) && throw(ArgumentError("u2 must be invertible"))
    left_factor = U1^k_left * U2^k_left
    right_factor = adjoint(U2)^k_right * adjoint(U1)^k_right
    sequential = U1^k_left * (U2^k_left * Value * adjoint(U2)^k_right) *
                 adjoint(U1)^k_right
    ordered = left_factor * Value * right_factor
    collapsed = (U1 * U2)^k_left * Value * adjoint(U1 * U2)^k_right
    maxabs(X) = maximum(abs, X; init=zero(real(zero(T))))
    return (
        sequential_order_residual = maxabs(sequential - ordered),
        noncommutativity_residual = maxabs(U1 * U2 - U2 * U1),
        invalid_collapsed_power_residual = maxabs(ordered - collapsed),
    )
end

"""
    siegel_interior_drazin_report(Z)

Numerically inspect the finite-dimensional interior implication formalized by
`drazin_radical_eq_zero_of_isStrictPosIm`: if the Hermitian operator imaginary
part `(Z-Z')/(2im)` is strictly positive, `Z` is injective, and its Drazin
radical vanishes. This computes the ordinary inverse for the finite matrix and
reports residuals; it is a floating-point diagnostic, not a Lean certificate.
Positive definiteness is checked by Cholesky factorization, without an
eigendecomposition. The input may be nonnormal: no commutation between its
Hermitian real and imaginary parts is assumed.
"""
function siegel_interior_drazin_report(Z::AbstractMatrix{<:Complex})
    size(Z, 1) == size(Z, 2) || throw(DimensionMismatch("Z must be square"))
    size(Z, 1) > 0 || throw(ArgumentError("the carrier dimension must be positive"))
    Zc = Matrix{ComplexF64}(Z)
    B = (Zc - adjoint(Zc)) / (2im)
    Bherm = Hermitian((B + adjoint(B)) / 2)
    factor = try
        cholesky(Bherm; check=true)
    catch err
        err isa PosDefException || rethrow()
        throw(ArgumentError("the operator imaginary part must be positive definite"))
    end
    ZD = inv(Zc)
    Id = Matrix{ComplexF64}(I, size(Zc, 1), size(Zc, 1))
    P = Zc * ZD
    Q = Id - P
    Nrad = Zc * Q
    maxabs(A) = maximum(abs, A; init=0.0)
    return (
        imaginary_part_positive_definite = true,
        minimum_cholesky_diagonal = minimum(real, diag(factor.L)),
        inverse_left = maxabs(ZD * Zc - Id),
        inverse_right = maxabs(Zc * ZD - Id),
        core_projector_idempotent = maxabs(P * P - P),
        radical_projector = maxabs(Q),
        drazin_radical = maxabs(Nrad),
    )
end

end # module

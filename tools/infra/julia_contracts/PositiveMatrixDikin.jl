# SPDX-License-Identifier: Apache-2.0
"""
    PositiveMatrixDikin

Floating-point implementation of the full, generally noncommuting matrix
Dikin geometry proved in `InfoGeometry.Analysis.PositiveMatrixDikin`. For a
Hermitian positive-definite base matrix `P` and Hermitian perturbation `H`,
the intrinsic squared radius is
`tr((P^(-1/2) * H * P^(-1/2))^2)`, evaluated by a Cholesky congruence.
"""
module PositiveMatrixDikin

using LinearAlgebra

export dikin_trace_quadratic, dikin_unit_step_report,
       neg_logdet_congruence_report, neg_logdet_directional_report

function _square_dimension(A, name)
    n, m = size(A)
    n == m || throw(DimensionMismatch("$name must be square"))
    return n
end

function _hermitian_checked(A, name, tolerance)
    scale = max(1.0, opnorm(A))
    residual = opnorm(A - adjoint(A)) / scale
    residual <= tolerance || throw(ArgumentError("$name must be Hermitian (relative defect $residual)"))
    return residual
end

function _normalized_variation(P::AbstractMatrix, H::AbstractMatrix; tolerance::Real)
    n = _square_dimension(P, "base matrix")
    _square_dimension(H, "variation") == n || throw(DimensionMismatch("matrix dimensions must agree"))
    _hermitian_checked(P, "base matrix", tolerance)
    _hermitian_checked(H, "variation", tolerance)
    F = cholesky(Hermitian(Matrix(P)); check=true)
    L = F.L
    B = L \ Matrix(H) / adjoint(L)
    defect = opnorm(B - adjoint(B)) / max(1.0, opnorm(B))
    defect <= 10tolerance ||
        throw(ArgumentError("normalized variation lost Hermitian symmetry (defect $defect)"))
    return F, B
end

"""
    dikin_trace_quadratic(P, H; tolerance=1e-10)

Compute the noncommutative trace form `tr((P⁻¹H)^2)` for finite Hermitian
matrices. The Cholesky-normalized Hermitian representative is used to avoid an
explicit inverse. Inputs are checked for Hermitian symmetry and `P` is checked
positive definite by Cholesky factorization.
"""
function dikin_trace_quadratic(P::AbstractMatrix, H::AbstractMatrix; tolerance::Real=1e-10)
    _, B = _normalized_variation(P, H; tolerance)
    value = real(tr(B * B))
    scale = max(1.0, opnorm(B)^2)
    value >= -tolerance * scale ||
        throw(ArithmeticError("computed trace quadratic is significantly negative: $value"))
    return max(value, 0.0)
end

"""
    neg_logdet_directional_report(P, H; tolerance=1e-10)

Evaluate the actual directional derivative formulas for `-logdet(P)` on the
finite Hermitian positive-definite cone. The returned first, second, and third
derivatives are `-tr(P⁻¹H)`, `tr((P⁻¹H)^2)`, and `-2tr((P⁻¹H)^3)`, evaluated
through a Cholesky-normalized Hermitian representative. The report includes
the self-concordance and barrier-parameter residuals corresponding to
`LogDetDirectionalSelfConcordance.lean`; these are floating-point diagnostics,
not proof certificates.
"""
function neg_logdet_directional_report(P::AbstractMatrix, H::AbstractMatrix;
                                       tolerance::Real=1e-10)
    _, B = _normalized_variation(P, H; tolerance)
    qraw = real(tr(B * B))
    scale = max(1.0, opnorm(B)^2)
    qraw >= -tolerance * scale ||
        throw(ArithmeticError("computed Hessian is significantly negative: $qraw"))
    q = max(qraw, 0.0)
    first = -real(tr(B))
    third = -2real(tr(B * B * B))
    third_bound = 2q^(3 / 2)
    gradient_bound = sqrt(size(P, 1)) * sqrt(q)
    return (
        first_derivative = first,
        second_derivative = q,
        second_derivative_raw = qraw,
        third_derivative = third,
        third_bound = third_bound,
        third_bound_slack = third_bound - abs(third),
        gradient_bound = gradient_bound,
        gradient_bound_slack = gradient_bound - abs(first),
        cubic_form = real(tr(B * B * B)),
        dimension = size(P, 1),
    )
end

"""
    dikin_unit_step_report(P, H; tolerance=1e-10)

Return the computed squared Dikin radius, its square root, lower/upper Loewner
margin estimates, and whether `P + H` passed a positive-definiteness check.
When the squared radius is below one, the exact theorem states that `P + H` is
positive definite; the returned fields are floating-point diagnostics, not a
machine-checked certificate.
"""
function dikin_unit_step_report(P::AbstractMatrix, H::AbstractMatrix; tolerance::Real=1e-10)
    F, B = _normalized_variation(P, H; tolerance)
    q = dikin_trace_quadratic(P, H; tolerance)
    radius = sqrt(q)
    spectrum = eigvals(Hermitian((B + adjoint(B)) / 2))
    lower_margin = minimum(spectrum) + radius
    upper_margin = radius - maximum(spectrum)
    stepped = Matrix(P) + Matrix(H)
    positive_definite_step = isposdef(Hermitian(stepped))
    return (
        squared_radius = q,
        radius = radius,
        lower_normalized_margin = lower_margin,
        upper_normalized_margin = upper_margin,
        positive_definite_step = positive_definite_step,
        inside_unit_ellipsoid = q < 1,
        cholesky_factor = F,
    )
end

"""
    neg_logdet_congruence_report(P, H, C; tolerance=1e-10)

Numerically check the finite-dimensional congruence identities for the
negative log-determinant potential and its Hessian on the Hermitian positive
definite cone. For invertible `C`, the potential shift is
`-2log(abs(det(C)))`, independent of `P`, and the Hessian trace quadratic is
unchanged when both the base `P` and direction `H` are transformed by
`X ↦ C*X*C'`. It also compares the repeated-direction third derivative
`-2real(tr((P⁻¹H)^3))` before and after congruence. Returned residuals are
floating-point diagnostics, not proof certificates.
"""
function neg_logdet_congruence_report(P::AbstractMatrix, H::AbstractMatrix,
                                     C::AbstractMatrix; tolerance::Real=1e-10)
    n = _square_dimension(P, "base matrix")
    _square_dimension(H, "variation") == n ||
        throw(DimensionMismatch("base and variation dimensions must agree"))
    _square_dimension(C, "congruence matrix") == n ||
        throw(DimensionMismatch("congruence matrix dimension must agree"))
    _hermitian_checked(P, "base matrix", tolerance)
    _hermitian_checked(H, "variation", tolerance)
    cholesky(Hermitian(Matrix(P)); check=true)
    logabsdet_C, det_C = logabsdet(Matrix(C))
    iszero(det_C) && throw(SingularException(n))

    transformed_P = C * P * adjoint(C)
    transformed_H = C * H * adjoint(C)
    cholesky(Hermitian(Matrix(transformed_P)); check=true)

    potential_before = -logdet(Hermitian(Matrix(P)))
    potential_after = -logdet(Hermitian(Matrix(transformed_P)))
    expected_shift = -2logabsdet_C
    hessian_before = dikin_trace_quadratic(P, H; tolerance)
    hessian_after = dikin_trace_quadratic(transformed_P, transformed_H; tolerance)
    third_before = neg_logdet_directional_report(P, H; tolerance).third_derivative
    third_after = neg_logdet_directional_report(
        transformed_P, transformed_H; tolerance).third_derivative
    return (
        potential_before = potential_before,
        potential_after = potential_after,
        expected_potential_after = potential_before + expected_shift,
        potential_shift_residual = potential_after - potential_before - expected_shift,
        hessian_before = hessian_before,
        hessian_after = hessian_after,
        hessian_residual = hessian_after - hessian_before,
        third_directional_before = third_before,
        third_directional_after = third_after,
        third_directional_residual = third_after - third_before,
    )
end

end # module

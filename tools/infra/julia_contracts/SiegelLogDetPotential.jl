# SPDX-License-Identifier: Apache-2.0
"""
    SiegelLogDetPotential

Finite-matrix numerical implementation of the Siegel fractional-linear action
and the log-determinant potential identity proved in
`InfoGeometry.Modular.SiegelLogDetPotentialBridge`. This is a numerical
experiment over `Matrix{ComplexF64}`, not an infinite-dimensional operator
implementation or a proof certificate.
"""
module SiegelLogDetPotential

using LinearAlgebra

export op_imaginary_part, siegel_logdet_potential_report,
       siegel_logdet_shift_cocycle_report,
       operator_sp2_logvolume_report,
       operator_sp2_logvolume_cocycle_report

function _square_dimension(A, name)
    n, m = size(A)
    n == m || throw(DimensionMismatch("$name must be square"))
    return n
end

"""Hermitian imaginary part `(Z - Z')/(2im)` of a complex square matrix."""
function op_imaginary_part(Z::AbstractMatrix)
    _square_dimension(Z, "Z")
    eltype(Z) <: Complex || throw(ArgumentError("Z must have complex entries"))
    return (Z - adjoint(Z)) / (2im)
end

"""
    operator_sp2_logvolume_report(A, B, C, D, Z; tolerance=1e-10)

Check the finite-dimensional `Sp₂(Matrix(n,ℂ))` log-volume identity with
matrix-valued coefficients:

    Im((A*Z+B)*(C*Z+D)^-1) = (C*Z+D)^-* Im(Z) (C*Z+D)^-1
    -log|det Im(Znew)| = -log|det Im(Z)| + 2log|det(C*Z+D)|.

The function numerically checks all six defining star-symplectic equations
for `(A,B,C,D)`, invertibility, and the two displayed residuals. Matrix-valued
coefficients need not commute with `Z`. It does not certify the Lean theorem.
"""
function operator_sp2_logvolume_report(A::AbstractMatrix, B::AbstractMatrix,
                                       C::AbstractMatrix, D::AbstractMatrix,
                                       Z::AbstractMatrix; tolerance::Real=1e-10)
    n = _square_dimension(Z, "Z")
    all(size(M) == (n, n) for M in (A, B, C, D)) ||
        throw(DimensionMismatch("A, B, C, and D must match Z"))
    eltype(Z) <: Complex || throw(ArgumentError("Z must have complex entries"))
    T = promote_type(eltype(A), eltype(B), eltype(C), eltype(D), eltype(Z), ComplexF64)
    AA, BB, CC, DD, ZZ = map(M -> Matrix{T}(M), (A, B, C, D, Z))
    Iₙ = Matrix{T}(I, n, n)
    maxabs(M) = maximum(abs, M; init=zero(real(zero(T))))
    relres(M, R) = opnorm(M - R) / max(1.0, opnorm(M), opnorm(R))

    # Julia's adjoint is the matrix involution used by the Lean `StarRing`.
    group_residuals = (
        ac = relres(adjoint(AA) * CC, adjoint(CC) * AA),
        bd = relres(adjoint(BB) * DD, adjoint(DD) * BB),
        ad_cb = relres(adjoint(AA) * DD - adjoint(CC) * BB, Iₙ),
        ab = relres(AA * adjoint(BB), BB * adjoint(AA)),
        cd = relres(CC * adjoint(DD), DD * adjoint(CC)),
        ad_bc = relres(AA * adjoint(DD) - BB * adjoint(CC), Iₙ),
    )
    maximum(values(group_residuals)) <= tolerance ||
        throw(ArgumentError("coefficient blocks fail the Sp₂ star-relations"))

    J = CC * ZZ + DD
    iszero(det(J)) && throw(ArgumentError("C*Z+D must be invertible"))
    Jinv = inv(J)
    Znew = (AA * ZZ + BB) * Jinv
    Y = op_imaginary_part(ZZ)
    Ynew = op_imaginary_part(Znew)
    cholesky(Hermitian(Matrix(Y)); check=true)
    cholesky(Hermitian(Matrix(Ynew)); check=true)
    congruent_Y = adjoint(Jinv) * Y * Jinv
    congruence_residual = relres(Ynew, congruent_Y)
    potential_before = -logdet(Hermitian(Matrix(Y)))
    potential_after = -logdet(Hermitian(Matrix(Ynew)))
    expected_shift = 2 * logabsdet(J)[1]
    return (
        transformed_point = Znew,
        automorphy_factor = J,
        group_residuals = group_residuals,
        coefficient_noncommutation = maxabs(CC * ZZ - ZZ * CC),
        potential_before = potential_before,
        potential_after = potential_after,
        expected_potential_after = potential_before + expected_shift,
        potential_shift_residual = potential_after - potential_before - expected_shift,
        imaginary_part_congruence_residual = congruence_residual,
    )
end

"""
    operator_sp2_logvolume_cocycle_report(A1, B1, C1, D1,
                                          A2, B2, C2, D2, Z; tolerance=1e-10)

Numerically check the additive log-volume cocycle for two successive
matrix-valued `Sp₂(Matrix(n,ℂ))` actions. The block product is formed in the
noncommutative order `g1*g2`, so `(g1*g2)⋅Z = g1⋅(g2⋅Z)`. The returned report
compares the composed action, its automorphy factor, and its log-volume shift
with the sequential values. These are floating-point diagnostics, not proof
certificates.
"""
function operator_sp2_logvolume_cocycle_report(
        A1::AbstractMatrix, B1::AbstractMatrix,
        C1::AbstractMatrix, D1::AbstractMatrix,
        A2::AbstractMatrix, B2::AbstractMatrix,
        C2::AbstractMatrix, D2::AbstractMatrix,
        Z::AbstractMatrix; tolerance::Real=1e-10)
    second = operator_sp2_logvolume_report(A2, B2, C2, D2, Z; tolerance)
    first_after_second = operator_sp2_logvolume_report(
        A1, B1, C1, D1, second.transformed_point; tolerance)

    A12 = A1 * A2 + B1 * C2
    B12 = A1 * B2 + B1 * D2
    C12 = C1 * A2 + D1 * C2
    D12 = C1 * B2 + D1 * D2
    composed = operator_sp2_logvolume_report(A12, B12, C12, D12, Z; tolerance)

    sequential_shift =
        (second.potential_after - second.potential_before) +
        (first_after_second.potential_after - first_after_second.potential_before)
    composed_shift = composed.potential_after - composed.potential_before
    sequential_factor = first_after_second.automorphy_factor * second.automorphy_factor
    scale = max(1.0, opnorm(composed.transformed_point),
                opnorm(first_after_second.transformed_point))
    factor_scale = max(1.0, opnorm(composed.automorphy_factor),
                       opnorm(sequential_factor))
    return (
        sequential_shift = sequential_shift,
        composed_shift = composed_shift,
        potential_cocycle_residual = composed_shift - sequential_shift,
        sequential_logdet_shift = 2 * logabsdet(first_after_second.automorphy_factor)[1] +
                                  2 * logabsdet(second.automorphy_factor)[1],
        composed_logdet_shift = 2 * logabsdet(composed.automorphy_factor)[1],
        determinant_cocycle_residual =
            2 * logabsdet(composed.automorphy_factor)[1] -
            2 * logabsdet(first_after_second.automorphy_factor)[1] -
            2 * logabsdet(second.automorphy_factor)[1],
        action_residual = opnorm(composed.transformed_point -
                                 first_after_second.transformed_point) / scale,
        automorphy_factor_residual = opnorm(composed.automorphy_factor -
                                             sequential_factor) / factor_scale,
        second_action = second,
        first_after_second_action = first_after_second,
        composed_action = composed,
    )
end

"""
    siegel_logdet_potential_report(S, Z; tolerance=1e-10)

For a real symplectic matrix `S = [A B; C D]` and a complex symmetric matrix
`Z` with positive-definite Hermitian imaginary part, compute

    Znew = (A*Z + B) / (C*Z + D)
    -logdet(Im(Znew)) + logdet(Im(Z))

and compare the change against `2log(abs(det(C*Z + D)))`. The returned
congruence, positivity, and potential residuals are floating-point diagnostics.
"""
function siegel_logdet_potential_report(S::AbstractMatrix, Z::AbstractMatrix;
                                        tolerance::Real=1e-10)
    n = _square_dimension(Z, "Z")
    size(S) == (2n, 2n) ||
        throw(DimensionMismatch("S must have size $(2n)×$(2n) for this Z"))
    eltype(S) <: Real || throw(ArgumentError("S must have real entries"))
    eltype(Z) <: Complex || throw(ArgumentError("Z must have complex entries"))

    scaleZ = max(1.0, opnorm(Z))
    opnorm(Z - transpose(Z)) <= tolerance * scaleZ ||
        throw(ArgumentError("Z must be complex symmetric"))

    T = promote_type(eltype(S), Float64)
    Iₙ = Matrix{T}(I, n, n)
    Oₙ = zeros(T, n, n)
    J = [Oₙ Iₙ; -Iₙ Oₙ]
    symplectic_residual = opnorm(transpose(S) * J * S - J) /
                          max(1.0, opnorm(J))
    symplectic_residual <= tolerance ||
        throw(ArgumentError("S must be symplectic (relative defect $symplectic_residual)"))

    A = Matrix{T}(S[1:n, 1:n])
    B = Matrix{T}(S[1:n, n+1:2n])
    C = Matrix{T}(S[n+1:2n, 1:n])
    D = Matrix{T}(S[n+1:2n, n+1:2n])
    W = C * Z + D
    logabsdet_W, det_W = logabsdet(W)
    iszero(det_W) && throw(SingularException(n))

    Y = op_imaginary_part(Z)
    cholesky(Hermitian(Matrix(Y)); check=true)
    Znew = (A * Z + B) / W
    Ynew = op_imaginary_part(Znew)
    cholesky(Hermitian(Matrix(Ynew)); check=true)

    Winv = inv(W)
    congruent_Y = adjoint(Winv) * Y * Winv
    congruence_residual = opnorm(Ynew - congruent_Y) /
                          max(1.0, opnorm(Ynew), opnorm(congruent_Y))
    potential_before = -logdet(Hermitian(Matrix(Y)))
    potential_after = -logdet(Hermitian(Matrix(Ynew)))
    expected_shift = 2logabsdet_W
    return (
        transformed_point = Znew,
        automorphy_determinant_logabs = logabsdet_W,
        potential_before = potential_before,
        potential_after = potential_after,
        expected_potential_after = potential_before + expected_shift,
        potential_shift_residual = potential_after - potential_before - expected_shift,
        imaginary_part_congruence_residual = congruence_residual,
        symplectic_residual = symplectic_residual,
        transformed_imaginary_part_positive = true,
    )
end

"""
    siegel_logdet_shift_cocycle_report(S1, S2, Z; tolerance=1e-10)

Numerically check the additive cocycle law for the log-determinant shift under
two successive real symplectic actions. The group product convention is
`(S1*S2)⋅Z = S1⋅(S2⋅Z)`. The returned residuals compare both the transformed
point and the total potential shift. They are floating-point diagnostics.
"""
function siegel_logdet_shift_cocycle_report(S1::AbstractMatrix, S2::AbstractMatrix,
                                             Z::AbstractMatrix; tolerance::Real=1e-10)
    second = siegel_logdet_potential_report(S2, Z; tolerance)
    first_after_second = siegel_logdet_potential_report(
        S1, second.transformed_point; tolerance)
    composed = siegel_logdet_potential_report(S1 * S2, Z; tolerance)

    sequential_shift =
        (second.potential_after - second.potential_before) +
        (first_after_second.potential_after - first_after_second.potential_before)
    composed_shift = composed.potential_after - composed.potential_before
    sequential_determinant_shift = 2 * (
        second.automorphy_determinant_logabs +
        first_after_second.automorphy_determinant_logabs)
    composed_determinant_shift = 2 * composed.automorphy_determinant_logabs
    action_scale = max(1.0, opnorm(composed.transformed_point),
                       opnorm(first_after_second.transformed_point))
    return (
        sequential_shift = sequential_shift,
        composed_shift = composed_shift,
        cocycle_residual = composed_shift - sequential_shift,
        sequential_determinant_shift = sequential_determinant_shift,
        composed_determinant_shift = composed_determinant_shift,
        determinant_cocycle_residual =
            composed_determinant_shift - sequential_determinant_shift,
        action_residual = opnorm(composed.transformed_point -
                                 first_after_second.transformed_point) / action_scale,
        second_action = second,
        first_after_second_action = first_after_second,
        composed_action = composed,
    )
end

end # module

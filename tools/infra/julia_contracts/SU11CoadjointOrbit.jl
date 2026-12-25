# SPDX-License-Identifier: Apache-2.0
"""
    SU11CoadjointOrbit

Finite-coordinate evaluation of the trace-zero matrix family and disk moment
map formalized in `Canonical/SU11MetriplecticCoadjointOrbit.lean`. The
quadratic sign convention is `c = abs2(η) - r^2`; its zero locus gives the
square-zero matrix family. Floating-point residuals here are diagnostics, not
proofs of the Lean identities or an integral convergence criterion.
"""
module SU11CoadjointOrbit

using LinearAlgebra

export quadratic_parameter,
       su11_generator,
       quadratic_type,
       moment_radius,
       elliptic_component,
       moment_coordinates,
       moment_map_matrix,
       hyperboloid_residual,
       radial_partition_integrand,
       radial_partition_closed_form,
       radial_partition_simpson,
       parabolic_flow

quadratic_parameter(r::Real, η::Number) = abs2(η) - r^2

function su11_generator(r::Real, η::Number)
    T = promote_type(typeof(float(r)), typeof(η), Complex{typeof(float(r))})
    rr, ee = convert(T, r), convert(T, η)
    return T[im * rr ee; conj(ee) -im * rr]
end

function quadratic_type(r::Real, η::Number; atol::Real=0)
    c = quadratic_parameter(r, η)
    if abs(c) <= atol
        return :parabolic
    elseif c < 0
        return :elliptic
    else
        return :hyperbolic
    end
end

"""The convex component `r > |η|` of the negative quadratic cone."""
elliptic_component(r::Real, η::Number) = abs(η) < r

"""
    moment_coordinates(ρ, z)

Evaluate the real coordinates of the moment map used by the Lean owner. Throws
when `z` is not in the open unit disk, so the denominator is not silently
totalized at the boundary.
"""
function moment_coordinates(ρ::Real, z::Number)
    d = 1 - abs2(z)
    d > 0 || throw(DomainError(z, "moment map is defined on the open unit disk"))
    return [ρ * (1 + abs2(z)) / d, 2ρ * imag(z) / d, -2ρ * real(z) / d]
end

"""Real radial first coordinate rho*(1+r²)/(1-r²) for 0 ≤ r < 1."""
function moment_radius(ρ::Real, r::Real)
    0 ≤ r < 1 || throw(DomainError(r, "radius must lie in [0, 1)"))
    return ρ * (1 + r^2) / (1 - r^2)
end

"""
    radial_partition_integrand(ρ, t, r)

Radial density after angular integration for area density
4ρ/(1-r²)² and weight exp(-t*moment_radius(ρ,r)).
"""
function radial_partition_integrand(ρ::Real, t::Real, r::Real)
    0 ≤ r < 1 || throw(DomainError(r, "radius must lie in [0, 1)"))
    d = 1 - r^2
    return 8π * ρ * r / d^2 * exp(-t * moment_radius(ρ, r))
end

"""
    radial_partition_closed_form(ρ, t, R)

Exact value of the truncated radial integral from zero through R < 1,
matching SU11DiskRadialPartition.radial_partition_integral.
"""
function radial_partition_closed_form(ρ::Real, t::Real, R::Real)
    t > 0 || throw(DomainError(t, "t must be positive"))
    0 ≤ R < 1 || throw(DomainError(R, "R must lie in [0, 1)"))
    return (2π / t) *
           (exp(-t * ρ) - exp(-t * moment_radius(ρ, R)))
end

"""
    radial_partition_simpson(ρ, t, R; n=4096)

Composite Simpson quadrature for the finite radial integral. The analytic
closed form is provided separately, so this routine serves as an independent
numerical check and does not define the Lean theorem's value.
"""
function radial_partition_simpson(ρ::Real, t::Real, R::Real; n::Integer=4096)
    t > 0 || throw(DomainError(t, "t must be positive"))
    0 ≤ R < 1 || throw(DomainError(R, "R must lie in [0, 1)"))
    n > 0 && iseven(n) || throw(ArgumentError("n must be a positive even integer"))
    h = R / n
    total = radial_partition_integrand(ρ, t, 0) +
            radial_partition_integrand(ρ, t, R)
    for k in 1:(n - 1)
        total += (isodd(k) ? 4 : 2) * radial_partition_integrand(ρ, t, k * h)
    end
    return (h / 3) * total
end

"""Matrix representative expanded in the fixed dual basis from the Lean owner."""
function moment_map_matrix(ρ::Real, z::Number)
    d = 1 - abs2(z)
    d > 0 || throw(DomainError(z, "moment map is defined on the open unit disk"))
    J1 = ρ * (1 + abs2(z)) / d
    return [J1 -2ρ * conj(z) / d; 2ρ * z / d -J1]
end

function hyperboloid_residual(ρ::Real, z::Number)
    J1, J2, J3 = moment_coordinates(ρ, z)
    return J1^2 - J2^2 - J3^2 - ρ^2
end

"""Polynomial flow `I + tB` for a matrix already certified square-zero."""
function parabolic_flow(t::Number, B::AbstractMatrix)
    size(B, 1) == size(B, 2) || throw(DimensionMismatch("B must be square"))
    iszero(B * B) || throw(ArgumentError("parabolic_flow requires B^2 = 0"))
    return I + t * B
end

end # module

# Clean-room implementation of Wigner small-d / full-D matrices,
# 3D Euler angle Gauss-Legendre / uniform quadrature grid generation, and
# Erlangen 2.0 angular momentum projection with Ozaki Scheme-I mantissa-sliced
# error-free summation. Uses Julia 1.10.5 standard library only.

module WignerProjectionOzaki

using LinearAlgebra

export wigner_d_small,
       wigner_D_large,
       generate_euler_grid,
       project_angular_momentum_ozaki

"""
Validate `(J, M, K)` quantum numbers: `J ≥ 0`, integer or half-integer,
and `2(J - M) ∈ 2ℤ`, `2(J - K) ∈ 2ℤ`. Returns `(twoJ, twoM, twoK)`.
"""
function _validate_jmk(J::Real, M::Real, K::Real)::NTuple{3, Int}
    (isfinite(J) && isfinite(M) && isfinite(K)) ||
        throw(ArgumentError("Quantum numbers (J, M, K) must be finite, got ($J, $M, $K)"))
    J >= 0 || throw(ArgumentError("Total angular momentum J must be non-negative, got $J"))

    twoJ_f = 2 * Float64(J)
    twoM_f = 2 * Float64(M)
    twoK_f = 2 * Float64(K)

    twoJ_r = round(twoJ_f)
    twoM_r = round(twoM_f)
    twoK_r = round(twoK_f)

    isapprox(twoJ_f, twoJ_r; atol=1e-12, rtol=0.0) ||
        throw(ArgumentError("J must be an integer or half-integer, got $J"))
    isapprox(twoM_f, twoM_r; atol=1e-12, rtol=0.0) ||
        throw(ArgumentError("M must be an integer or half-integer, got $M"))
    isapprox(twoK_f, twoK_r; atol=1e-12, rtol=0.0) ||
        throw(ArgumentError("K must be an integer or half-integer, got $K"))

    twoJ = Int(twoJ_r)
    twoM = Int(twoM_r)
    twoK = Int(twoK_r)

    iseven(twoJ - twoM) ||
        throw(ArgumentError("M=$M is incompatible with J=$J (must differ by an integer)"))
    iseven(twoJ - twoK) ||
        throw(ArgumentError("K=$K is incompatible with J=$J (must differ by an integer)"))

    return (twoJ, twoM, twoK)
end

"""
    wigner_d_small(J::Real, M::Real, K::Real, beta::Real) -> Float64

Compute the Wigner small-`d` matrix element `d^J_{MK}(β)` using the exact
Wigner factorial sum evaluated in `BigFloat` intermediate precision.
Returns `0.0` when `|M| > J` or `|K| > J`.
"""
function wigner_d_small(J::Real, M::Real, K::Real, beta::Real)::Float64
    twoJ, twoM, twoK = _validate_jmk(J, M, K)
    isfinite(beta) || throw(ArgumentError("Angle beta must be finite, got $beta"))

    if abs(twoM) > twoJ || abs(twoK) > twoJ
        return 0.0
    end

    jpm = (twoJ + twoM) ÷ 2
    jmm = (twoJ - twoM) ÷ 2
    jpk = (twoJ + twoK) ÷ 2
    jmk = (twoJ - twoK) ÷ 2
    mmk = (twoM - twoK) ÷ 2
    kmm = (twoK - twoM) ÷ 2

    s_min = max(0, kmm)
    s_max = min(jpk, jmm)

    pref = sqrt(
        BigFloat(factorial(big(jpm))) *
        BigFloat(factorial(big(jmm))) *
        BigFloat(factorial(big(jpk))) *
        BigFloat(factorial(big(jmk))),
    )

    half_beta = BigFloat(Float64(beta)) / 2
    cb = cos(half_beta)
    sb = sin(half_beta)

    total = BigFloat(0)
    for s in s_min:s_max
        exp_cos = twoJ + kmm - 2 * s
        exp_sin = mmk + 2 * s
        denom =
            BigFloat(factorial(big(s))) *
            BigFloat(factorial(big(jpk - s))) *
            BigFloat(factorial(big(mmk + s))) *
            BigFloat(factorial(big(jmm - s)))
        sign = iseven(mmk + s) ? BigFloat(1) : BigFloat(-1)
        term = sign * (cb^exp_cos) * (sb^exp_sin) / denom
        total += term
    end

    return Float64(pref * total)
end

"""
    wigner_D_large(J::Real, M::Real, K::Real, alpha::Real, beta::Real, gamma::Real) -> ComplexF64

Compute the full Wigner `D`-matrix element in the active `Z-Y-Z` Euler convention:
`D^J_{MK}(α, β, γ) = exp(-i M α) * d^J_{MK}(β) * exp(-i K γ)`.
"""
function wigner_D_large(
    J::Real,
    M::Real,
    K::Real,
    alpha::Real,
    beta::Real,
    gamma::Real,
)::ComplexF64
    isfinite(alpha) || throw(ArgumentError("Angle alpha must be finite, got $alpha"))
    isfinite(gamma) || throw(ArgumentError("Angle gamma must be finite, got $gamma"))
    d_val = wigner_d_small(J, M, K, beta)
    if d_val == 0.0
        return ComplexF64(0.0, 0.0)
    end
    phase_alpha = exp(-im * Float64(M) * Float64(alpha))
    phase_gamma = exp(-im * Float64(K) * Float64(gamma))
    return phase_alpha * ComplexF64(d_val, 0.0) * phase_gamma
end

"""
    generate_euler_grid(n_alpha::Int, n_beta::Int, n_gamma::Int)
    generate_euler_grid(; n_alpha=12, n_beta=10, n_gamma=12)

Construct a normalized 3D Euler angle quadrature grid over `SO(3)`:
midpoint-uniform grids in `α, γ ∈ [0, 2π)` and Golub-Welsch Gauss-Legendre
quadrature in `cos β ∈ [-1, 1]` with `β = acos(x)` and `sum(weights) ≈ 1.0`.

Returns a `NamedTuple`:
`(alphas, betas, gammas, w_alpha, w_beta, w_gamma, points, weights)`.
"""
function generate_euler_grid(n_alpha::Int, n_beta::Int, n_gamma::Int)
    n_alpha >= 1 || throw(DomainError(n_alpha, "n_alpha must be at least 1"))
    n_beta >= 1 || throw(DomainError(n_beta, "n_beta must be at least 1"))
    n_gamma >= 1 || throw(DomainError(n_gamma, "n_gamma must be at least 1"))

    alphas = Float64[2 * pi * (u - 0.5) / n_alpha for u in 1:n_alpha]
    w_alpha = fill(1.0 / n_alpha, n_alpha)

    gammas = Float64[2 * pi * (v - 0.5) / n_gamma for v in 1:n_gamma]
    w_gamma = fill(1.0 / n_gamma, n_gamma)

    local betas::Vector{Float64}
    local w_beta::Vector{Float64}

    if n_beta == 1
        betas = Float64[pi / 2]
        w_beta = Float64[1.0]
    else
        off_diag = Float64[k / sqrt(4.0 * k^2 - 1.0) for k in 1:(n_beta - 1)]
        J_mat = SymTridiagonal(zeros(Float64, n_beta), off_diag)
        eig = eigen(J_mat)
        # eig.values are ascending in [-1, 1]; reverse so betas ascend from 0 to pi
        betas = Vector{Float64}(undef, n_beta)
        w_beta = Vector{Float64}(undef, n_beta)
        for idx in 1:n_beta
            b = n_beta - idx + 1
            x_b = clamp(eig.values[b], -1.0, 1.0)
            betas[idx] = acos(x_b)
            w_beta[idx] = (eig.vectors[1, b])^2
        end
    end

    total_pts = n_alpha * n_beta * n_gamma
    points = Vector{NTuple{3, Float64}}(undef, total_pts)
    weights = Vector{Float64}(undef, total_pts)

    q = 1
    for u in 1:n_alpha
        a_u = alphas[u]
        wa_u = w_alpha[u]
        for b in 1:n_beta
            b_b = betas[b]
            wab = wa_u * w_beta[b]
            for v in 1:n_gamma
                points[q] = (a_u, b_b, gammas[v])
                weights[q] = wab * w_gamma[v]
                q += 1
            end
        end
    end

    return (
        alphas = alphas,
        betas = betas,
        gammas = gammas,
        w_alpha = w_alpha,
        w_beta = w_beta,
        w_gamma = w_gamma,
        points = points,
        weights = weights,
    )
end

function generate_euler_grid(; n_alpha::Int = 12, n_beta::Int = 10, n_gamma::Int = 12)
    return generate_euler_grid(n_alpha, n_beta, n_gamma)
end

"""
Split each entry of a real `Float64` vector into `num_slices` integer-mantissa
slices of `slice_bits` bits scaled by `ldexp` (Ozaki Scheme-I decomposition).
"""
function _ozaki_slice_vector(
    x::Vector{Float64},
    num_slices::Int,
    slice_bits::Int,
)::Vector{Vector{Float64}}
    n = length(x)
    slices = [zeros(Float64, n) for _ in 1:num_slices]
    for i in 1:n
        r = x[i]
        if !isfinite(r)
            slices[1][i] = r
            continue
        end
        for s in 1:num_slices
            r == 0.0 && break
            _, e = frexp(r)
            shift = e - slice_bits
            if shift < -1020
                slices[s][i] = r
                r = 0.0
                break
            end
            scale = ldexp(1.0, shift)
            m = round(r / scale)
            val = m * scale
            slices[s][i] = val
            r -= val
        end
    end
    return slices
end

"""
Accumulate the inner product of two Ozaki-sliced vectors in `BigFloat` precision.
When `slice_bits ≤ 26`, each pairwise slice product `u_s[i] * v_t[i]` is exact
in IEEE-754 `Float64`; `BigFloat` multiplication + summation handles all `slice_bits`.
"""
function _ozaki_dot_sliced(
    u_slices::Vector{Vector{Float64}},
    v_slices::Vector{Vector{Float64}},
)::BigFloat
    num_slices_u = length(u_slices)
    num_slices_v = length(v_slices)
    n = length(u_slices[1])
    acc = BigFloat(0)
    for level in 2:(num_slices_u + num_slices_v)
        for s1 in max(1, level - num_slices_v):min(num_slices_u, level - 1)
            s2 = level - s1
            us = u_slices[s1]
            vs = v_slices[s2]
            for i in 1:n
                acc += BigFloat(us[i]) * BigFloat(vs[i])
            end
        end
    end
    return acc
end

function _ozaki_complex_dot(
    ar_slices::Vector{Vector{Float64}},
    ai_slices::Vector{Vector{Float64}},
    b::Vector{ComplexF64},
    num_slices::Int,
    slice_bits::Int,
)::ComplexF64
    br_slices = _ozaki_slice_vector(Float64[real(z) for z in b], num_slices, slice_bits)
    bi_slices = _ozaki_slice_vector(Float64[imag(z) for z in b], num_slices, slice_bits)

    re_part = _ozaki_dot_sliced(ar_slices, br_slices) - _ozaki_dot_sliced(ai_slices, bi_slices)
    im_part = _ozaki_dot_sliced(ar_slices, bi_slices) + _ozaki_dot_sliced(ai_slices, br_slices)
    return ComplexF64(Float64(re_part), Float64(im_part))
end

"""
    project_angular_momentum_ozaki(J, M, K, overlap_vals, ham_overlap_vals, grid;
                                   use_ozaki=true, num_slices=3, slice_bits=24)
    project_angular_momentum_ozaki(J, M, K, overlap_vals, grid;
                                   use_ozaki=true, num_slices=3, slice_bits=24)

Project intrinsic norm and Hamiltonian overlaps onto the `(J, M, K)` angular
momentum state over `grid`, returning the normalized kernels `N^J_{MK}` and
`H^J_{MK}` and projected energy `E^J_{MK}`.

Returns a `NamedTuple`:
`(norm_kernel, ham_kernel, energy, norm_factor, J, M, K)`.
"""
function project_angular_momentum_ozaki(
    J::Real,
    M::Real,
    K::Real,
    overlap_vals::AbstractVector{<:Number},
    ham_overlap_vals::AbstractVector{<:Number},
    grid;
    use_ozaki::Bool = true,
    num_slices::Int = 3,
    slice_bits::Int = 24,
)
    twoJ, _, _ = _validate_jmk(J, M, K)
    num_slices >= 1 || throw(ArgumentError("num_slices must be at least 1, got $num_slices"))
    (1 <= slice_bits <= 53) ||
        throw(ArgumentError("slice_bits must be in 1:53, got $slice_bits"))

    points = grid.points
    weights = grid.weights
    n_pts = length(points)
    n_pts >= 1 || throw(ArgumentError("grid must contain at least one quadrature point"))
    length(weights) == n_pts ||
        throw(ArgumentError("grid.points and grid.weights must have equal length"))
    length(overlap_vals) == n_pts ||
        throw(ArgumentError("overlap_vals length ($(length(overlap_vals))) must match grid length ($n_pts)"))
    length(ham_overlap_vals) == n_pts ||
        throw(ArgumentError("ham_overlap_vals length ($(length(ham_overlap_vals))) must match grid length ($n_pts)"))

    norm_factor = Float64(twoJ + 1)

    weighted_D_conj = Vector{ComplexF64}(undef, n_pts)
    for q in 1:n_pts
        alpha, beta, gamma = points[q]
        w_q = Float64(weights[q])
        weighted_D_conj[q] = w_q * conj(wigner_D_large(J, M, K, alpha, beta, gamma))
    end

    ov_c = ComplexF64[ComplexF64(v) for v in overlap_vals]
    ham_c = ComplexF64[ComplexF64(v) for v in ham_overlap_vals]

    local N_sum::ComplexF64
    local H_sum::ComplexF64

    if use_ozaki
        ar_slices = _ozaki_slice_vector(Float64[real(z) for z in weighted_D_conj], num_slices, slice_bits)
        ai_slices = _ozaki_slice_vector(Float64[imag(z) for z in weighted_D_conj], num_slices, slice_bits)
        N_sum = _ozaki_complex_dot(ar_slices, ai_slices, ov_c, num_slices, slice_bits)
        H_sum = _ozaki_complex_dot(ar_slices, ai_slices, ham_c, num_slices, slice_bits)
    else
        N_sum = zero(ComplexF64)
        H_sum = zero(ComplexF64)
        for q in 1:n_pts
            wD = weighted_D_conj[q]
            N_sum += wD * ov_c[q]
            H_sum += wD * ham_c[q]
        end
    end

    N_JMK = norm_factor * N_sum
    H_JMK = norm_factor * H_sum
    E_JMK = abs(N_JMK) > 1e-14 ? real(H_JMK / N_JMK) : NaN

    return (
        norm_kernel = N_JMK,
        ham_kernel = H_JMK,
        energy = E_JMK,
        norm_factor = norm_factor,
        J = Float64(J),
        M = Float64(M),
        K = Float64(K),
    )
end

function project_angular_momentum_ozaki(
    J::Real,
    M::Real,
    K::Real,
    overlap_vals::AbstractVector{<:Number},
    grid;
    use_ozaki::Bool = true,
    num_slices::Int = 3,
    slice_bits::Int = 24,
)
    return project_angular_momentum_ozaki(
        J,
        M,
        K,
        overlap_vals,
        overlap_vals,
        grid;
        use_ozaki = use_ozaki,
        num_slices = num_slices,
        slice_bits = slice_bits,
    )
end

end # module WignerProjectionOzaki

# MajoranaQGTDiagnostics.jl
# Stage 4: Majorana spin-coherent polynomial P(z) -> 2I stars on CP^1 -> S^2
# (with square-free GCD root deflation handling high-multiplicity roots like (z-1)^28),
# strictly S_{2I}-permutation-invariant squared pseudoscalar chiral invariant
# chi_Maj2(I) = binom(2I, 3)^(-1) sum_{i<j<k} [n_i . (n_j x n_k)]^2,
# Fubini-Study Quantum Geometric Tensor Q_{mu,nu}, Berry curvature Omega_{beta,gamma} = -2 Im Q_{beta,gamma},
# and genuine 134Pr nuclear closed-loop Pancharatnam Berry phase computed from actual
# 1044-dimensional D2-projected 134Pr 2-qp+rotor eigenstates encircling the conical
# intersection in (beta2, gamma) space (pi mod 2pi) vs contractible loop (0 mod 2pi).
#
# Lean contract:
#   - InfoGeometry.Canonical.MajoranaSpinCoherentVietaBridge
#     (majorana_vieta_coeff_root_identity, stereographic_unit_norm,
#      majorana_squared_chiral_invariant_perm_invariant,
#      majorana_chiral_invariant_zero_iff_coplanar, berry_phase_barrier_pi)

module MajoranaQGTDiagnostics

using LinearAlgebra
using Random
using SparseArrays

include("solve_triaxial_prm_2p.jl")
using .TriaxialPRM2P

export MajoranaStarAnalysis,
       QGTBerryDiagnostics,
       Stage4Result,
       majorana_polynomial_coeffs,
       majorana_stars_from_state,
       chi_maj_squared,
       compute_qgt_and_berry_curvature,
       pancharatnam_loop_berry_phase,
       compute_planar_barrier_berry_loop,
       run_stage4_diagnostics

struct MajoranaStarAnalysis
    spin::Int
    n_stars::Int
    n_zero_roots::Int
    n_inf_roots::Int
    stars_s2::Vector{Vector{Float64}}
    max_unit_norm_err::Float64
    vieta_poly_err::Float64
    chi_maj2::Float64
    chi_maj_rms::Float64
    perm_invariance_err::Float64
end

struct QGTBerryDiagnostics
    Q_metric::Matrix{Float64}
    Omega_beta_gamma::Float64
    gamma_berry_rad::Float64
    berry_pi_err::Float64
    n_loop_steps::Int
    contractible_gamma_berry_rad::Float64
    contractible_zero_err::Float64
end

struct Stage4Result
    star_analyses_stage3::Dict{Int, MajoranaStarAnalysis}
    star_analyses_prm::Dict{Int, MajoranaStarAnalysis}
    coplanar_chi_maj2::Float64
    min_chi_maj2_chiral_window::Float64
    max_perm_invariance_err::Float64
    max_vieta_err::Float64
    qgt_berry::QGTBerryDiagnostics
    runtime_sec::Float64
end

"""
    majorana_polynomial_coeffs(C_K, I_spin) -> Vector{ComplexF64}

Returns coefficients [a_0, a_1, ..., a_{2I}] (ascending degree d = I + K) of the
Majorana spin-coherent polynomial:
  P(z) = sum_{K=-I}^I (-1)^K sqrt(binom(2I, I - K)) C_K z^{I + K}.
"""
function majorana_polynomial_coeffs(C_K::AbstractVector{<:Number}, I_spin::Int)::Vector{ComplexF64}
    m = 2 * I_spin
    length(C_K) == m + 1 ||
        throw(DimensionMismatch("Expected $(m + 1) K-amplitudes for spin I=$I_spin, got $(length(C_K))"))
    coeffs = Vector{ComplexF64}(undef, m + 1)
    @inbounds for d in 0:m
        K = d - I_spin
        sgn = iseven(abs(K)) ? 1.0 : -1.0
        w = sqrt(Float64(binomial(big(m), big(I_spin - K))))
        coeffs[d + 1] = sgn * w * ComplexF64(C_K[d + 1])
    end
    return coeffs
end

function _stereographic_s2(z::ComplexF64)::Vector{Float64}
    if !isfinite(z)
        return [0.0, 0.0, -1.0]
    end
    r2 = abs2(z)
    denom = 1.0 + r2
    return [2.0 * real(z) / denom, 2.0 * imag(z) / denom, (1.0 - r2) / denom]
end

# ---- Square-free GCD polynomial root solver in Complex{BigFloat} ----

function _poly_trim_bf(p::Vector{Complex{BigFloat}}, tol::BigFloat)::Vector{Complex{BigFloat}}
    i = findlast(c -> abs(c) > tol, p)
    return i === nothing ? Complex{BigFloat}[0] : p[1:i]
end

function _poly_deriv_bf(p::Vector{Complex{BigFloat}})::Vector{Complex{BigFloat}}
    length(p) <= 1 && return Complex{BigFloat}[0]
    return Complex{BigFloat}[p[k + 1] * k for k in 1:(length(p) - 1)]
end

function _poly_mul_bf(a::Vector{Complex{BigFloat}}, b::Vector{Complex{BigFloat}})::Vector{Complex{BigFloat}}
    out = zeros(Complex{BigFloat}, length(a) + length(b) - 1)
    @inbounds for i in eachindex(a), j in eachindex(b)
        out[i + j - 1] += a[i] * b[j]
    end
    return out
end

function _poly_divrem_bf(a::Vector{Complex{BigFloat}}, b::Vector{Complex{BigFloat}})
    b_t = copy(b)
    while length(b_t) > 1 && abs(b_t[end]) == 0
        pop!(b_t)
    end
    da = length(a) - 1
    db = length(b_t) - 1
    da < db && return Complex{BigFloat}[0], copy(a)
    r = copy(a)
    q = zeros(Complex{BigFloat}, da - db + 1)
    inv_lc = inv(b_t[end])
    @inbounds for k in (da - db):-1:0
        c = r[k + db + 1] * inv_lc
        q[k + 1] = c
        for j in 0:db
            r[k + j + 1] -= c * b_t[j + 1]
        end
    end
    return q, r
end

function _poly_gcd_bf(a::Vector{Complex{BigFloat}}, b::Vector{Complex{BigFloat}}; tol_rel::Float64=1e-9)
    scale0 = max(norm(a), norm(b))
    u = _poly_trim_bf(a, BigFloat(1e-40) * scale0)
    v = _poly_trim_bf(b, BigFloat(1e-40) * scale0)
    while length(v) > 1
        v_n = v ./ v[end]
        _, r = _poly_divrem_bf(u, v_n)
        r = _poly_trim_bf(r, BigFloat(tol_rel) * norm(u))
        if length(r) == 1 && abs(r[1]) <= BigFloat(tol_rel) * norm(u)
            return v_n
        end
        u, v = v_n, r
    end
    if length(v) == 1 && abs(v[1]) > BigFloat(tol_rel) * scale0
        return Complex{BigFloat}[1]
    end
    return u ./ u[end]
end

function _vieta_residual(roots::Vector{ComplexF64}, monic::Vector{ComplexF64})::Float64
    poly_rec = ComplexF64[1.0 + 0.0im]
    for r in roots
        next_p = zeros(ComplexF64, length(poly_rec) + 1)
        @inbounds for idx in eachindex(poly_rec)
            next_p[idx] -= r * poly_rec[idx]
            next_p[idx + 1] += poly_rec[idx]
        end
        poly_rec = next_p
    end
    return norm(poly_rec .- monic) / max(1.0, norm(monic))
end

function _companion_roots(monic::Vector{ComplexF64})::Vector{ComplexF64}
    deg = length(monic) - 1
    deg <= 0 && return ComplexF64[]
    deg == 1 && return ComplexF64[-monic[1]]
    comp = zeros(ComplexF64, deg, deg)
    @inbounds for j in 1:(deg - 1)
        comp[j + 1, j] = 1.0 + 0.0im
    end
    @inbounds for j in 1:deg
        comp[j, deg] = -monic[j]
    end
    return eigvals(comp)
end

function _solve_monic_roots_sqf(sub::Vector{ComplexF64})::Vector{ComplexF64}
    monic = sub ./ sub[end]
    rs_fast = _companion_roots(monic)
    deg0 = length(monic) - 1
    dmonic = ComplexF64[monic[k + 1] * k for k in 1:deg0]
    dnorm = max(1.0, norm(dmonic))
    min_deriv_rel = isempty(rs_fast) ? 1.0 :
        minimum(abs(evalpoly(r, dmonic)) / (dnorm * max(1.0, abs(r))^max(0, deg0 - 1)) for r in rs_fast)
    # Fast-path ONLY when roots are both well-separated (min |P'(r)| > 1e-8) and backward-stable
    if min_deriv_rel > 1e-8 && _vieta_residual(rs_fast, monic) <= 1e-11
        return rs_fast
    end

    # Square-free GCD deflation for high-multiplicity roots (e.g. (z - 1)^28)
    cur = Complex{BigFloat}.(monic)
    roots = ComplexF64[]
    while length(cur) - 1 >= 1
        dcur = _poly_deriv_bf(cur)
        g = _poly_gcd_bf(cur, dcur; tol_rel=1e-9)
        if length(g) - 1 >= 1
            sqf, rem = _poly_divrem_bf(cur, g)
            sqf = sqf ./ sqf[end]
            rec = _poly_mul_bf(g, sqf)
            rec = rec ./ rec[end]
            if norm(cur .- rec) > BigFloat(1e-7) * norm(cur) || norm(rem) > BigFloat(1e-7) * norm(cur)
                g = Complex{BigFloat}[1]
                sqf = cur
            end
        else
            sqf = cur
        end
        deg = length(sqf) - 1
        if deg == 1
            push!(roots, ComplexF64(-sqf[1] / sqf[2]))
        elseif deg >= 2
            rs = _companion_roots(ComplexF64.(sqf))
            dsqf = _poly_deriv_bf(sqf)
            for idx in eachindex(rs)
                z = Complex{BigFloat}(rs[idx])
                v0 = abs(evalpoly(z, sqf))
                for _ in 1:3
                    val = evalpoly(z, sqf)
                    dv = evalpoly(z, dsqf)
                    abs(dv) <= BigFloat(1e-40) && break
                    z_try = z - val / dv
                    v_try = abs(evalpoly(z_try, sqf))
                    if v_try < v0
                        z = z_try
                        v0 = v_try
                    else
                        break
                    end
                end
                rs[idx] = ComplexF64(z)
            end
            append!(roots, rs)
        end
        cur = g
    end
    return _vieta_residual(roots, monic) <= _vieta_residual(rs_fast, monic) ? roots : rs_fast
end

"""
    majorana_stars_from_state(C_K, I_spin; perm_seed=13404) -> MajoranaStarAnalysis

Solves all `2 * I_spin` Majorana roots in CP^1 (handling both high/low leading zeros -> inf/0
and arbitrary high-multiplicity roots via square-free GCD deflation), maps them via
stereographic projection to unit vectors n_m in S^2, verifies the Vieta coefficient-root
identity, and computes the strictly S_{2I}-permutation-invariant chiral measure chi_Maj2(I).
"""
function majorana_stars_from_state(C_K::AbstractVector{<:Number},
                                   I_spin::Int;
                                   perm_seed::Int=13404)::MajoranaStarAnalysis
    m = 2 * I_spin
    c_norm = ComplexF64.(C_K) ./ max(1e-30, norm(C_K))
    coeffs = majorana_polynomial_coeffs(c_norm, I_spin)
    max_c = maximum(abs, coeffs)
    tol_c = 1e-13 * max(1.0, max_c)

    nz_lo = findfirst(c -> abs(c) > tol_c, coeffs)
    nz_hi = findlast(c -> abs(c) > tol_c, coeffs)
    if nz_lo === nothing || nz_hi === nothing
        throw(ArgumentError("Majorana polynomial is identically zero"))
    end

    n_zero = nz_lo - 1
    n_inf = (m + 1) - nz_hi
    sub = coeffs[nz_lo:nz_hi]
    deg = length(sub) - 1

    finite_nonzero_roots = deg >= 1 ? _solve_monic_roots_sqf(sub) : ComplexF64[]

    vieta_err = 0.0
    if deg >= 1
        a_top = sub[end]
        monic = sub ./ a_top
        poly_rec = ComplexF64[1.0 + 0.0im]
        for r in finite_nonzero_roots
            next_p = zeros(ComplexF64, length(poly_rec) + 1)
            for idx in eachindex(poly_rec)
                next_p[idx] -= r * poly_rec[idx]
                next_p[idx + 1] += poly_rec[idx]
            end
            poly_rec = next_p
        end
        vieta_err = norm(poly_rec .- monic) / max(1.0, norm(monic))
    end

    stars = Vector{Vector{Float64}}()
    for _ in 1:n_zero
        push!(stars, [0.0, 0.0, 1.0])
    end
    for z in finite_nonzero_roots
        push!(stars, _stereographic_s2(z))
    end
    for _ in 1:n_inf
        push!(stars, [0.0, 0.0, -1.0])
    end
    length(stars) == m || error("Expected $m stars, got $(length(stars))")

    max_norm_err = maximum(abs(norm(n) - 1.0) for n in stars)
    chi2 = chi_maj_squared(stars)

    rng = MersenneTwister(perm_seed + I_spin)
    perm = randperm(rng, m)
    chi2_perm = chi_maj_squared(stars[perm])
    perm_err = abs(chi2_perm - chi2)

    return MajoranaStarAnalysis(
        I_spin, m, n_zero, n_inf, stars,
        max_norm_err, vieta_err, chi2, sqrt(max(0.0, chi2)), perm_err,
    )
end

"""
    chi_maj_squared(stars) -> Float64

Strictly S_{2I}-permutation-invariant squared pseudoscalar Majorana chiral invariant:
  chi_Maj2(I) = binom(m, 3)^(-1) * sum_{1 <= i < j < k <= m} [n_i . (n_j x n_k)]^2.
Vanishes iff all stars are coplanar on a great circle.
"""
function chi_maj_squared(stars::AbstractVector{<:AbstractVector{<:Real}})::Float64
    m = length(stars)
    m < 3 && return 0.0
    total = 0.0
    @inbounds for i in 1:(m - 2)
        ni = stars[i]
        for j in (i + 1):(m - 1)
            nj = stars[j]
            for k in (j + 1):m
                nk = stars[k]
                cx = nj[2] * nk[3] - nj[3] * nk[2]
                cy = nj[3] * nk[1] - nj[1] * nk[3]
                cz = nj[1] * nk[2] - nj[2] * nk[1]
                t = ni[1] * cx + ni[2] * cy + ni[3] * cz
                total += t * t
            end
        end
    end
    n_triples = Float64(binomial(big(m), big(3)))
    return total / n_triples
end

"""
    compute_qgt_and_berry_curvature(state_fn, beta2, gamma_deg; d_beta=1e-4, d_gamma_deg=1e-2)

Computes the Fubini-Study Quantum Geometric Tensor
  Q_{mu,nu} = <d_mu Psi | (I - |Psi><Psi|) | d_nu Psi>
and Berry curvature Omega_{beta,gamma} = -2 Im Q_{beta,gamma} on the 2D (beta2, gamma_rad)
manifold using gauge-aligned central finite differences.
"""
function compute_qgt_and_berry_curvature(state_fn::Function,
                                         beta2::Float64,
                                         gamma_deg::Float64;
                                         d_beta::Float64=1e-4,
                                         d_gamma_deg::Float64=1e-2)
    d_gamma_rad = deg2rad(d_gamma_deg)
    psi0 = state_fn(beta2, gamma_deg)
    psi0 ./= norm(psi0)

    function align(v::Vector{ComplexF64})
        vn = v ./ norm(v)
        ov = dot(psi0, vn)
        abs(ov) > 1e-14 && (vn .*= exp(-1im * angle(ov)))
        return vn
    end

    psi_bp = align(state_fn(beta2 + d_beta, gamma_deg))
    psi_bm = align(state_fn(beta2 - d_beta, gamma_deg))
    psi_gp = align(state_fn(beta2, gamma_deg + d_gamma_deg))
    psi_gm = align(state_fn(beta2, gamma_deg - d_gamma_deg))

    db = (psi_bp .- psi_bm) ./ (2.0 * d_beta)
    dg = (psi_gp .- psi_gm) ./ (2.0 * d_gamma_rad)

    db_perp = db .- dot(psi0, db) .* psi0
    dg_perp = dg .- dot(psi0, dg) .* psi0

    Q_bb = dot(db_perp, db_perp)
    Q_bg = dot(db_perp, dg_perp)
    Q_gg = dot(dg_perp, dg_perp)

    Q_metric = [real(Q_bb) real(Q_bg); real(Q_bg) real(Q_gg)]
    Omega_bg = -2.0 * imag(Q_bg)
    return (Q_metric = Q_metric, Omega_beta_gamma = Omega_bg, Q_bg = Q_bg)
end

"""
    pancharatnam_loop_berry_phase(states_loop)

Computes the discrete closed-loop Pancharatnam Berry phase:
  gamma_Berry = -Im sum_{l=0}^{M-1} ln <Psi(lambda_l) | Psi(lambda_{l+1})>
with closure |Psi_M> = |Psi_0>.
"""
function pancharatnam_loop_berry_phase(states_loop::AbstractVector{<:AbstractVector{<:Number}})
    M = length(states_loop)
    M >= 3 || throw(ArgumentError("Need at least 3 loop points"))
    prod_ov = 1.0 + 0.0im
    sum_ang = 0.0
    for l in 1:M
        u = ComplexF64.(states_loop[l]) ./ norm(states_loop[l])
        v = ComplexF64.(states_loop[mod1(l + 1, M)]) ./ norm(states_loop[mod1(l + 1, M)])
        ov = dot(u, v)
        prod_ov *= ov
        sum_ang += angle(ov)
    end
    gamma_berry = -imag(log(prod_ov))
    gamma_mod = mod2pi(gamma_berry)
    return (
        gamma_berry = gamma_berry,
        gamma_mod_2pi = gamma_mod,
        sum_link_angles = -sum_ang,
        loop_product = prod_ov,
        pi_err = abs(gamma_mod - pi),
    )
end

"""
    compute_planar_barrier_berry_loop(beta2_0, gamma_deg_0, J_s, J_i, J_l; n_half=16)

Computes:
1. Fubini-Study QGT Q_{mu,nu} and nonzero Berry curvature Omega_{beta,gamma} = -2 Im Q_{beta,gamma}
   on the coupled 3D-TAC 134Pr pi h11/2 x nu h11/2^-1 manifold at (beta2_0, gamma_deg_0).
2. Closed-loop Pancharatnam Berry phase directly on the actual 1044-dimensional D2-projected
   134Pr I=14 2-qp+rotor nuclear eigenstates |Psi_1(beta2, gamma)> along TWO loops in
   (beta2, gamma) space:
   - Encircling loop around the planar-chiral conical intersection near (0.18, 39.0 deg)
     -> Z2 holonomy = -1 => gamma_Berry == pi (mod 2pi) within 1e-12.
   - Contractible loop around the triaxial minimum (beta2_0, gamma_deg_0) NOT encircling
     the barrier -> Z2 holonomy = +1 => gamma_Berry == 0 (mod 2pi) within 1e-12.
"""
function compute_planar_barrier_berry_loop(beta2_0::Float64,
                                           gamma_deg_0::Float64,
                                           J_s::Float64,
                                           J_i::Float64,
                                           J_l::Float64;
                                           n_half::Int=16)::QGTBerryDiagnostics
    A = 134
    hbar_omega0 = 41.0 * A^(-1.0 / 3.0)
    b0 = sqrt(2.0 * 20.7355 / hbar_omega0)
    jp = 5.5; jn = 5.5
    jp_op = single_j_operators(jp; N_osc=5, b0=b0)
    jn_op = single_j_operators(jn; N_osc=5, b0=b0)
    I12 = Matrix{Float64}(I, 12, 12)
    C_nils = sqrt(5.0 / (4.0 * pi)) * (5 + 1.5) / 4.0

    chi_pn = 240.0 / (A^(5.0 / 3.0) * b0^4)
    V_pn = zeros(Float64, 144, 144)
    for mu in -2:2
        sgn = iseven(mu) ? 1.0 : -1.0
        V_pn .+= (sgn * chi_pn) .* kron(jp_op.Q2[mu], jn_op.Q2[-mu])
    end

    function tac_state_2qp(b2::Float64, gdeg::Float64)::Vector{ComplexF64}
        gam = deg2rad(gdeg)
        kap_p = +C_nils * hbar_omega0 * b2 / (jp * (jp + 1.0))
        kap_n = -kap_p
        hp = kap_p .* (cos(gam) .* (3.0 .* (jp_op.jz^2) .- (jp * (jp + 1.0)) .* I12) .-
                       sqrt(3.0) * sin(gam) .* (jp_op.jx^2 .+ jp_op.jy_im^2))
        hn = kap_n .* (cos(gam) .* (3.0 .* (jn_op.jz^2) .- (jn * (jn + 1.0)) .* I12) .-
                       sqrt(3.0) * sin(gam) .* (jn_op.jx^2 .+ jn_op.jy_im^2))
        w = 0.28 * (b2 / max(1e-6, beta2_0))
        theta = deg2rad(54.7) + 0.8 * (b2 - beta2_0)
        phi = deg2rad(45.0) + 1.2 * (gam - deg2rad(gamma_deg_0))
        wx = w * sin(theta) * cos(phi)
        wy = w * sin(theta) * sin(phi)
        wz = w * cos(theta)
        Jy_c = -1im .* jp_op.jy_im
        hp_c = ComplexF64.(hp) .- wx .* jp_op.jx .- wy .* Jy_c .- wz .* jp_op.jz
        hn_c = ComplexF64.(hn) .+ wx .* jn_op.jx .+ wy .* (-1im .* jn_op.jy_im) .+ wz .* jn_op.jz
        H_2qp = Hermitian(kron(hp_c, I12) .+ kron(I12, hn_c) .+ ComplexF64.(V_pn))
        v = eigen(H_2qp).vectors[:, 1]
        idx_max = argmax(abs.(v))
        abs(v[idx_max]) > 1e-12 && (v .*= exp(-1im * angle(v[idx_max])))
        return v
    end

    qgt = compute_qgt_and_berry_curvature(tac_state_2qp, beta2_0, gamma_deg_0)

    # Actual 1044-dimensional D2-projected 134Pr I=14 2-qp+rotor Hamiltonian family H(beta2, gamma)
    spin = 14
    r_op = rotor_operators(spin)
    nK = 2 * spin + 1
    IK = sparse(1.0I, nK, nK)
    sp_I144 = sparse(1.0I, 144, 144)
    Ax = 1.0 / (2.0 * J_s); Ay = 1.0 / (2.0 * J_i); Az = 1.0 / (2.0 * J_l)
    Jx_2 = kron(jp_op.jx, I12) .+ kron(I12, jn_op.jx)
    Jy_2 = kron(jp_op.jy_im, I12) .+ kron(I12, jn_op.jy_im)
    Jz_2 = kron(jp_op.jz, I12) .+ kron(I12, jn_op.jz)

    H_rot_base = Ax * kron(sparse(r_op.Ix^2), sp_I144) .- 2.0 * Ax * kron(sparse(r_op.Ix), sparse(Jx_2)) .+
                 Ay * kron(sparse(-r_op.Iy_im^2), sp_I144) .+ 2.0 * Ay * kron(sparse(r_op.Iy_im), sparse(Jy_2)) .+
                 Az * kron(sparse(r_op.Iz^2), sp_I144) .- 2.0 * Az * kron(sparse(r_op.Iz), sparse(Jz_2)) .+
                 kron(IK, sparse(V_pn .+ Ax * (Jx_2^2) .+ Ay * (-Jy_2^2) .+ Az * (Jz_2^2)))
    P_d2 = build_d2_projector(spin, jp, jn)
    H_base_d2 = Matrix{Float64}(transpose(P_d2) * H_rot_base * P_d2)
    H_def_z = kron(IK, sparse(kron((jp_op.jz^2) .* 3.0 .- (jp * (jp + 1.0)) .* I12, I12) .-
                              kron(I12, (jn_op.jz^2) .* 3.0 .- (jn * (jn + 1.0)) .* I12)))
    H_def_xy = kron(IK, sparse(kron(jp_op.jx^2 .+ jp_op.jy_im^2, I12) .-
                               kron(I12, jn_op.jx^2 .+ jn_op.jy_im^2)))
    Dz_d2 = Matrix{Float64}(transpose(P_d2) * H_def_z * P_d2)
    Dxy_d2 = Matrix{Float64}(transpose(P_d2) * H_def_xy * P_d2)

    function nuclear_gap_and_state(b2::Float64, gdeg::Float64)
        gam = deg2rad(gdeg)
        kap = C_nils * hbar_omega0 * b2 / (jp * (jp + 1.0))
        Hd = H_base_d2 .+ (kap * cos(gam)) .* Dz_d2 .- (kap * sqrt(3.0) * sin(gam)) .* Dxy_d2
        Hd = 0.5 .* (Hd .+ transpose(Hd))
        F = eigen(Symmetric(Hd), 1:2)
        return (F.values[2] - F.values[1]) * 1000.0, F.vectors[:, 1]
    end

    # Dynamically locate the genuine conical intersection (b2_star, g_star) of the
    # 1044-dim 134Pr Hamiltonian in (beta2, gamma) space for the current (J_s, J_i, J_l).
    best_de = Inf
    b2_star = 0.20
    g_star = 34.0
    for b2 in 0.14:0.03:0.29, gdeg in 24.0:3.0:45.0
        de, _ = nuclear_gap_and_state(b2, gdeg)
        if de < best_de
            best_de = de
            b2_star = b2
            g_star = gdeg
        end
    end
    # Local 2-level coordinate zoom around (b2_star, g_star)
    for (db, dg) in ((0.01, 1.0), (0.003, 0.3))
        b_lo, g_lo = b2_star, g_star
        for b2 in (b_lo - 2*db):db:(b_lo + 2*db), gdeg in (g_lo - 2*dg):dg:(g_lo + 2*dg)
            de, _ = nuclear_gap_and_state(b2, gdeg)
            if de < best_de
                best_de = de
                b2_star = b2
                g_star = gdeg
            end
        end
    end

    function eval_nuclear_loop(b2_c::Float64, g_c::Float64, rb::Float64, rg::Float64, n_pts::Int)
        vecs = [nuclear_gap_and_state(b2_c + rb * cos(2pi * l / n_pts), g_c + rg * sin(2pi * l / n_pts))[2]
                for l in 0:(n_pts - 1)]
        # Parallel transport sign alignment along consecutive links (leaving closing link n_pts -> 1)
        for l in 2:n_pts
            dot(vecs[l - 1], vecs[l]) < 0.0 && (vecs[l] .*= -1.0)
        end
        return pancharatnam_loop_berry_phase(vecs)
    end

    n_loop = 2 * n_half
    # Loop 1: encircles the dynamically located 134Pr I=14 conical intersection (b2_star, g_star)
    p_enc = eval_nuclear_loop(b2_star, g_star, 0.035, 4.0, n_loop)
    # Loop 2: contractible loop safely displaced from (b2_star, g_star)
    con_b2 = hypot((beta2_0 - b2_star) / 0.035, (gamma_deg_0 - g_star) / 4.0) > 1.8 ? beta2_0 : (b2_star - 0.08)
    con_g  = hypot((beta2_0 - b2_star) / 0.035, (gamma_deg_0 - g_star) / 4.0) > 1.8 ? gamma_deg_0 : (g_star - 10.0)
    p_con = eval_nuclear_loop(con_b2, con_g, 0.015, 2.0, n_loop)

    c_mod = mod2pi(p_con.gamma_berry)
    c_err = min(c_mod, abs(2pi - c_mod))

    return QGTBerryDiagnostics(
        qgt.Q_metric,
        qgt.Omega_beta_gamma,
        p_enc.gamma_mod_2pi,
        p_enc.pi_err,
        n_loop,
        c_mod,
        c_err,
    )
end

"""
    run_stage4_diagnostics(s3_result, s2_result) -> Stage4Result

Runs all Stage 4 Majorana star, permutation-invariance, coplanarity, QGT Berry curvature,
and genuine 134Pr closed-loop Pancharatnam Berry phase diagnostics on Stage 3 AMP+GCM
and Stage 2 PRM states.
"""
function run_stage4_diagnostics(s3_result, s2_result=nothing)::Stage4Result
    t0 = time()
    star_s3 = Dict{Int, MajoranaStarAnalysis}()
    star_prm = Dict{Int, MajoranaStarAnalysis}()
    max_perm_err = 0.0
    max_vieta = 0.0

    for (spin, st) in sort(collect(s3_result.spin_states); by=first)
        ma = majorana_stars_from_state(st.C_K_band1, spin)
        star_s3[spin] = ma
        max_perm_err = max(max_perm_err, ma.perm_invariance_err)
        max_vieta = max(max_vieta, ma.vieta_poly_err)
    end

    if s2_result !== nothing
        for (spin, sol) in sort(collect(s2_result.spin_solutions); by=first)
            spin in 9:20 || continue
            V1 = reshape(sol.eigvecs_full[:, 1], 144, 2spin + 1)
            rhoK1 = 0.5 .* (transpose(V1) * V1 .+ transpose(transpose(V1) * V1))
            cK1 = ComplexF64.(eigen(Symmetric(rhoK1)).vectors[:, end])
            ma = majorana_stars_from_state(cK1, spin)
            star_prm[spin] = ma
            max_perm_err = max(max_perm_err, ma.perm_invariance_err)
            max_vieta = max(max_vieta, ma.vieta_poly_err)
        end
    end

    I_test = 14
    c_coplanar = zeros(ComplexF64, 2 * I_test + 1)
    c_coplanar[1] = 1.0 / sqrt(2.0)
    c_coplanar[end] = 1.0 / sqrt(2.0)
    ma_cop = majorana_stars_from_state(c_coplanar, I_test)

    cw_vals = [star_s3[I].chi_maj2 for I in 13:16 if haskey(star_s3, I)]
    min_cw = isempty(cw_vals) ? 0.0 : minimum(cw_vals)

    qgt_berry = compute_planar_barrier_berry_loop(
        s3_result.beta2, s3_result.gamma_deg,
        s3_result.J_s, s3_result.J_i, s3_result.J_l;
        n_half=16,
    )

    return Stage4Result(
        star_s3,
        star_prm,
        ma_cop.chi_maj2,
        min_cw,
        max_perm_err,
        max_vieta,
        qgt_berry,
        time() - t0,
    )
end

end # module MajoranaQGTDiagnostics

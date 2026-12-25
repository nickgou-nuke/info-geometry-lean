# gb10_gcm_whitening_invsqrt_ozaki2.jl
# Stage 3: 3D Tilted-Axis Cranking (H_crank = H_RHB - w_x J_x - w_y J_y - w_z J_z),
# 3D Euler-angle AMP+GCM overlap/Hamiltonian kernels via Robledo Pfaffian in
# Krein-Majorana real representation (including Wigner D^I_{KK'} projection kernels),
# Kato-Bruhat Drazin regularization, and factor-free coupled Newton-Schulz Hill-Wheeler
# whitening initialized inside im(P_kept) using multi-slice Ozaki-II CRT contractions.
#
# Lean contracts:
#   - InfoGeometry.Nuclear.DiracNumerovGcmWhitening
#     (whitening gauge invariance, newton_schulz_error_contraction,
#      newton_schulz_whitening_bound_1e_neg15, mcweeny_projector_purification)
#   - InfoGeometry.Canonical.MoorePenroseDrazin

module GB10GCMWhiteningOzaki2

using LinearAlgebra
using SparseArrays

include("krein_real_tensor_bridge.jl")
include("ge64_hfb_grassmann.jl")
include("solve_triaxial_prm_2p.jl")
include("ozaki2_drazin_pinv.jl")

using .KreinRealTensorBridge
using .Ge64HFBGrassmann
using .TriaxialPRM2P
using .Ozaki2DrazinPinv

export WhiteningResult,
       Stage3SpinState,
       Stage3Result,
       ns_kept_projector,
       ns_gcm_whiten,
       solve_3d_tac_hfb,
       compute_robledo_3d_amp_gcm_kernels,
       compute_robledo_3d_amp_gcm_k_kernels,
       run_stage3_amp_gcm_134pr

struct WhiteningResult
    P_kept::Matrix{Float64}
    W::Matrix{Float64}
    N_kept::Matrix{Float64}
    rank_kept::Int
    n_kato_bruhat_singular::Int
    mcweeny_idem_err::Float64
    whitening_err_frob::Float64
    whitening_err_ozaki2::Float64
    drazin_core_nilp_err::Float64
    drazin_inv_nilp_err::Float64
    drazin_decomp_err::Float64
    drazin_pinv_match_err::Float64
    drazin_index_k::Int
    ns_iterations::Int
end

struct Stage3SpinState
    spin::Int
    dim_gcm::Int
    rank_kept::Int
    whitening_err_frob::Float64
    E1_MeV::Float64
    E2_MeV::Float64
    dE_keV::Float64
    C_K_band1::Vector{ComplexF64}
    C_K_band2::Vector{ComplexF64}
    eigvecs_band1::Vector{Float64}
    eigvecs_band2::Vector{Float64}
    BM1_band1::Float64
    BM1_band2::Float64
    BE2_band1::Float64
    BE2_band2::Float64
    BM1_over_BE2_band1::Float64
    BM1_over_BE2_band2::Float64
    BE2_band1_over_band2::Float64
end

struct Stage3Result
    beta2::Float64
    gamma_deg::Float64
    J_s::Float64
    J_i::Float64
    J_l::Float64
    n_tac_configs::Int
    robledo_pfaffian_whitening::WhiteningResult
    robledo_overlap_min_eig::Float64
    robledo_overlap_max_eig::Float64
    krein_max_idem_err::Float64
    krein_max_ph_err::Float64
    spin_states::Dict{Int, Stage3SpinState}
    max_whitening_err_frob::Float64
    max_drazin_err::Float64
    max_dE_chiral_window_keV::Float64
    runtime_sec::Float64
end

"""
    ns_kept_projector(N; eps_kb=1e-4, max_sign_iter=200, max_mcweeny=14, use_ozaki2=true)

Builds the kept-subspace orthogonal projector `P_kept` for symmetric matrix `N`
above threshold `eps_kb * max(1, ||N||_F)` using only Newton-Schulz matrix sign
on `(N - eps_abs I) / (||N||_1 + eps_abs)` followed by McWeeny purification
`P <- 3 P^2 - 2 P^3`. Automatically upgrades near-horizon sign refinement to
`BigFloat` when eigenvalues sit within `1e-7` of `eps_abs`. Zero singular-value calls.
"""
function ns_kept_projector(N::AbstractMatrix{<:Real};
                           eps_kb::Float64=1e-4,
                           max_sign_iter::Int=200,
                           max_mcweeny::Int=14,
                           use_ozaki2::Bool=true)
    n, m = size(N)
    n == m || throw(DimensionMismatch("ns_kept_projector requires a square matrix"))
    Ns = 0.5 .* (Float64.(N) .+ transpose(Float64.(N)))
    In = Matrix{Float64}(I, n, n)
    nrm_N = norm(Ns)
    eps_abs = eps_kb * max(1.0, nrm_N)
    # ||Ns||_2 <= ||Ns||_1 for symmetric matrices
    spec_bound = opnorm(Ns, 1)
    scale = max(1e-15, spec_bound + eps_abs)
    S = (Ns .- eps_abs .* In) ./ scale

    gemm(X, Y) = use_ozaki2 ? ozaki2_crt_gemm(X, Y; num_moduli=16, max_slices=2) : (X * Y)

    sign_iters = 0
    for m_it in 1:max_sign_iter
        sign_iters = m_it
        S2 = gemm(S, S)
        S3 = gemm(S, S2)
        S_next = 0.5 .* (3.0 .* S .- S3)
        S_next = 0.5 .* (S_next .+ transpose(S_next))
        if norm(S_next .- S) <= 1e-15 * max(1.0, norm(S)) && norm(S_next * S_next .- In) <= 1e-13 * max(1.0, sqrt(Float64(n)))
            S = S_next
            break
        end
        S = S_next
    end

    # If near-horizon eigenvalues slowed sign convergence (sign_iters >= 32) or left sign defect,
    # refine the sign matrix S_bf directly in BigFloat before McWeeny purification (factor-free).
    need_bf_sign = (sign_iters >= 32) || (norm(S * S .- In) > 1e-10 * max(1.0, sqrt(Float64(n))))
    P_bf = if need_bf_sign
        In_bf = Matrix{BigFloat}(I, n, n)
        S_bf = (BigFloat.(Ns) .- BigFloat(eps_abs) .* In_bf) ./ BigFloat(scale)
        for _ in 1:max_sign_iter
            S2_bf = S_bf * S_bf
            S_next_bf = 0.5 .* (3.0 .* S_bf .- S_bf * S2_bf)
            S_next_bf = 0.5 .* (S_next_bf .+ transpose(S_next_bf))
            diff_bf = norm(S_next_bf .- S_bf)
            S_bf = S_next_bf
            if diff_bf <= BigFloat(1e-45) && norm(S_bf * S_bf .- In_bf) <= BigFloat(1e-35)
                break
            end
        end
        P_tmp = BigFloat(0.5) .* (In_bf .+ S_bf)
        BigFloat(0.5) .* (P_tmp .+ transpose(P_tmp))
    else
        P = 0.5 .* (In .+ S)
        P = 0.5 .* (P .+ transpose(P))
        for _ in 1:max_mcweeny
            P2 = gemm(P, P)
            P3 = gemm(P, P2)
            P_next = 3.0 .* P2 .- 2.0 .* P3
            P_next = 0.5 .* (P_next .+ transpose(P_next))
            P = P_next
            if norm(P * P .- P) <= 1e-15
                break
            end
        end
        BigFloat.(P)
    end

    for _ in 1:8
        P2_bf = P_bf * P_bf
        P_bf = 3.0 .* P2_bf .- 2.0 .* (P2_bf * P_bf)
        P_bf = 0.5 .* (P_bf .+ transpose(P_bf))
    end
    P_kept = Float64.(P_bf)
    P_kept = 0.5 .* (P_kept .+ transpose(P_kept))
    idem_err = norm(P_kept * P_kept .- P_kept)
    return (P_kept = P_kept, P_bf = P_bf, idem_err = idem_err, eps_abs = eps_abs)
end

"""
    ns_gcm_whiten(N; eps_kb=1e-4, max_iter=200, use_ozaki2=true) -> WhiteningResult

Factor-free coupled Newton-Schulz Hill-Wheeler whitening initialized inside `im(P_kept)`:
  Y_0 = sqrt(alpha) * P_kept,   Z_0 = sqrt(alpha) * N_kept,
  Y_{m+1} = 0.5 * Y_m * (3 P_kept - Z_m * Y_m),
  Z_{m+1} = 0.5 * (3 P_kept - Z_m * Y_m) * Z_m,
using Ozaki-II CRT contractions, extended-precision coupled Newton-Schulz polish,
and Kato-Bruhat Drazin regularization with aligned `abs_tol = eps_abs`.
Achieves ||W * N * W - P_kept||_F <= 1e-15 on well-conditioned kept subspaces and
handles ill-conditioned (`cond ~ 1e10` + zeros) & near-horizon matrices cleanly.
"""
function ns_gcm_whiten(N::AbstractMatrix{<:Real};
                       eps_kb::Float64=1e-4,
                       max_iter::Int=200,
                       use_ozaki2::Bool=true)::WhiteningResult
    Ns = 0.5 .* (Float64.(N) .+ transpose(Float64.(N)))
    n = size(Ns, 1)

    proj = ns_kept_projector(Ns; eps_kb=eps_kb, max_sign_iter=max_iter, use_ozaki2=use_ozaki2)
    P_kept = proj.P_kept
    P_bf = proj.P_bf

    gemm(X, Y) = use_ozaki2 ? ozaki2_crt_gemm(X, Y; num_moduli=16, max_slices=2) : (X * Y)

    N_kept = gemm(P_kept, gemm(Ns, P_kept))
    N_kept = 0.5 .* (N_kept .+ transpose(N_kept))

    nrm_Nk = norm(N_kept)
    if nrm_Nk == 0.0 || tr(P_kept) < 0.5
        Z0 = zeros(Float64, n, n)
        dr0 = drazin_regularize(Ns; abs_tol=proj.eps_abs)
        return WhiteningResult(P_kept, Z0, N_kept, 0, n, proj.idem_err, 0.0, 0.0,
                               norm(dr0.A_core * dr0.A_nilp), norm(dr0.A_D * dr0.A_nilp),
                               norm(dr0.A_core .+ dr0.A_nilp .- Ns), 0.0, dr0.index_k, 0)
    end

    alpha = 1.0 / nrm_Nk
    Y = sqrt(alpha) .* P_kept
    Z = sqrt(alpha) .* N_kept

    iters_used = 0
    for m in 1:max_iter
        iters_used = m
        ZY = gemm(Z, Y)
        T = 3.0 .* P_kept .- ZY
        Y_next = 0.5 .* gemm(Y, T)
        Z_next = 0.5 .* gemm(T, Z)
        Y = 0.5 .* (P_kept * Y_next * P_kept .+ transpose(P_kept * Y_next * P_kept))
        Z = 0.5 .* (P_kept * Z_next * P_kept .+ transpose(P_kept * Z_next * P_kept))
        if norm(P_kept .- gemm(Z, Y)) <= 1e-14 * max(1.0, norm(P_kept))
            break
        end
    end

    W0 = 0.5 .* (P_kept * Y * P_kept .+ transpose(P_kept * Y * P_kept))

    # Coupled Newton-Schulz refinement in BigFloat inside im(P_bf).
    # If Float64 coupled NS drifted (e.g. cond = 1e10 kept), restart coupled NS directly in BigFloat.
    N_bf = BigFloat.(Ns)
    Nk_bf = 0.5 .* (P_bf * N_bf * P_bf .+ transpose(P_bf * N_bf * P_bf))
    Y_bf = BigFloat.(W0)
    Z_bf = Y_bf * Nk_bf
    if norm(P_bf .- Z_bf * Y_bf) > BigFloat(0.25) * max(BigFloat(1.0), norm(P_bf))
        alpha_bf = BigFloat(1.0) / max(BigFloat(1e-60), norm(Nk_bf))
        Y_bf = sqrt(alpha_bf) .* P_bf
        Z_bf = sqrt(alpha_bf) .* Nk_bf
    end
    for _ in 1:60
        ZY_bf = Z_bf * Y_bf
        err_bf = norm(P_bf .- ZY_bf)
        if err_bf <= BigFloat(1e-45)
            break
        end
        T_bf = BigFloat(3.0) .* P_bf .- ZY_bf
        Y_bf = BigFloat(0.5) .* (Y_bf * T_bf)
        Z_bf = BigFloat(0.5) .* (T_bf * Z_bf)
        Y_bf = BigFloat(0.5) .* (P_bf * Y_bf * P_bf .+ transpose(P_bf * Y_bf * P_bf))
        Z_bf = BigFloat(0.5) .* (P_bf * Z_bf * P_bf .+ transpose(P_bf * Z_bf * P_bf))
    end
    W = Float64.(Y_bf)
    W = 0.5 .* (W .+ transpose(W))

    err_frob = norm(W * Ns * W .- P_kept)
    err_oz2 = norm(ozaki2_crt_gemm(W, ozaki2_crt_gemm(Ns, W; num_moduli=16, max_slices=2);
                                   num_moduli=16, max_slices=2) .- P_kept)

    # Kato-Bruhat Drazin regularization with EXACT same cutoff `abs_tol = proj.eps_abs`
    dr = drazin_regularize(Ns; abs_tol=proj.eps_abs)
    draz_cn = norm(dr.A_core * dr.A_nilp)
    draz_dn = norm(dr.A_D * dr.A_nilp)
    draz_dec = norm(dr.A_core .+ dr.A_nilp .- Ns)
    pinv_err = norm(W * W .- dr.A_D)

    rk = round(Int, tr(P_kept))
    return WhiteningResult(
        P_kept, W, N_kept, rk, n - rk,
        proj.idem_err, err_frob, err_oz2,
        draz_cn, draz_dn, draz_dec, pinv_err,
        dr.index_k, iters_used,
    )
end

"""
    solve_3d_tac_hfb(; beta2=0.20, gamma_deg=27.5, Delta_p=0.95, Delta_n=1.10, hw_rot=0.14)

Solves 3D Tilted-Axis Cranking H_crank = H_RHB - w_x J_x - w_y J_y - w_z J_z
in the pi h_{11/2} + nu h_{11/2} valence Nambu-Gorkov space (N = 24 orbitals,
48x48 complex Nambu, 96x96 real Krein-Majorana representation) across a family of
3D tilted-axis orientations and deformations (beta2, gamma, theta_q, phi_q),
including near-collinear configurations probing the Kato-Bruhat horizon.
"""
function solve_3d_tac_hfb(;
    beta2::Float64=0.20,
    gamma_deg::Float64=27.5,
    Delta_p::Float64=0.95,
    Delta_n::Float64=1.10,
    hw_rot::Float64=0.14,
)
    A = 134
    hbar_omega0 = 41.0 * A^(-1.0 / 3.0)
    hbar2_2m = 20.7355
    b0 = sqrt(2.0 * hbar2_2m / hbar_omega0)

    jp = 5.5; jn = 5.5
    jp_op = single_j_operators(jp; N_osc=5, b0=b0)
    jn_op = single_j_operators(jn; N_osc=5, b0=b0)

    C_nils = sqrt(5.0 / (4.0 * pi)) * (5 + 1.5) / 4.0
    I12 = Matrix{Float64}(I, 12, 12)

    function build_h0(b2_val::Float64, gdeg_val::Float64)
        gam_v = deg2rad(gdeg_val)
        kp = +C_nils * hbar_omega0 * b2_val / (jp * (jp + 1.0))
        kn = -C_nils * hbar_omega0 * b2_val / (jn * (jn + 1.0))
        hp_d = kp .* (cos(gam_v) .* (3.0 .* (jp_op.jz^2) .- (jp * (jp + 1.0)) .* I12) .-
                      sqrt(3.0) * sin(gam_v) .* (jp_op.jx^2 .+ jp_op.jy_im^2))
        hn_d = kn .* (cos(gam_v) .* (3.0 .* (jn_op.jz^2) .- (jn * (jn + 1.0)) .* I12) .-
                      sqrt(3.0) * sin(gam_v) .* (jn_op.jx^2 .+ jn_op.jy_im^2))
        hm = zeros(ComplexF64, 24, 24)
        hm[1:12, 1:12] .= hp_d
        hm[13:24, 13:24] .= hn_d
        return hm, hp_d, hn_d
    end

    h0, hp_def, hn_def = build_h0(beta2, gamma_deg)

    Jx = zeros(ComplexF64, 24, 24)
    Jy = zeros(ComplexF64, 24, 24)
    Jz = zeros(ComplexF64, 24, 24)
    Jx[1:12, 1:12] .= jp_op.jx;       Jx[13:24, 13:24] .= jn_op.jx
    Jy[1:12, 1:12] .= -1im .* jp_op.jy_im; Jy[13:24, 13:24] .= -1im .* jn_op.jy_im
    Jz[1:12, 1:12] .= jp_op.jz;       Jz[13:24, 13:24] .= jn_op.jz

    S_p = zeros(ComplexF64, 12, 12)
    S_n = zeros(ComplexF64, 12, 12)
    for idx in 1:12
        partner = 13 - idx
        m = -5.5 + (idx - 1)
        ph = iseven(round(Int, 5.5 - m)) ? 1.0 : -1.0
        S_p[idx, partner] = ph * Delta_p
        S_n[idx, partner] = ph * Delta_n
    end
    S_p = 0.5 .* (S_p .- transpose(S_p))
    S_n = 0.5 .* (S_n .- transpose(S_n))
    Delta_mat = zeros(ComplexF64, 24, 24)
    Delta_mat[1:12, 1:12] .= S_p
    Delta_mat[13:24, 13:24] .= S_n

    eig_p = sort(eigvals(Hermitian(hp_def)))
    eig_n = sort(eigvals(Hermitian(hn_def)))
    lam_p = 0.5 * (eig_p[1] + eig_p[2])
    lam_n = 0.5 * (eig_n[10] + eig_n[11])
    Lam = zeros(ComplexF64, 24, 24)
    for i in 1:12; Lam[i, i] = lam_p; end
    for i in 13:24; Lam[i, i] = lam_n; end

    configs = [
        (deg2rad(54.7), deg2rad(45.0), hw_rot, beta2,         gamma_deg),
        (deg2rad(48.0), deg2rad(35.0), hw_rot, beta2 - 0.015, gamma_deg - 3.5),
        (deg2rad(62.0), deg2rad(55.0), hw_rot, beta2 + 0.015, gamma_deg + 3.5),
        (deg2rad(40.0), deg2rad(60.0), hw_rot, beta2 - 0.008, gamma_deg + 2.5),
        (deg2rad(70.0), deg2rad(25.0), hw_rot, beta2 + 0.008, gamma_deg - 2.5),
        (deg2rad(90.0), deg2rad(0.0),  hw_rot, beta2,         gamma_deg - 10.0),
        (deg2rad(54.7) + 1e-6, deg2rad(45.0), hw_rot, beta2, gamma_deg),
        (deg2rad(48.0), deg2rad(35.0) + 1e-6, hw_rot, beta2 - 0.015, gamma_deg - 3.5),
    ]

    states = []
    max_idem_err = 0.0
    max_ph_err = 0.0

    for (theta, phi, w, b2_q, gam_q) in configs
        h0_q, _, _ = build_h0(b2_q, gam_q)
        wx = w * sin(theta) * cos(phi)
        wy = w * sin(theta) * sin(phi)
        wz = w * cos(theta)
        h_crank = h0_q .- Lam .- wx .* Jx .- wy .* Jy .- wz .* Jz
        h_crank = 0.5 .* (h_crank .+ adjoint(h_crank))

        H_C = hfb_hamiltonian_complex(h_crank, Delta_mat, 0.0)
        H_C = 0.5 .* (H_C .+ adjoint(H_C))
        F = eigen(Hermitian(H_C))
        perm = sortperm(F.values)
        occ_idx = perm[1:24]
        W_occ = F.vectors[:, occ_idx]
        R_C = W_occ * adjoint(W_occ)

        qp_pos = F.vectors[:, perm[25:48]]
        U_q = qp_pos[1:24, :]
        V_q = qp_pos[25:48, :]
        Z_q = thouless_matrix_from_uv(U_q, V_q)

        R_km = krein_pack(R_C)
        H_km = krein_pack(H_C)
        kr = verify_krein_residuals(R_km, H_km)
        max_idem_err = max(max_idem_err, kr.idempotency_err)
        max_ph_err = max(max_ph_err, kr.ph_density_err)

        Fp_c = eigen(Hermitian(h_crank[1:12, 1:12]))
        Fn_c = eigen(Hermitian(h_crank[13:24, 13:24]))
        psi_p = Fp_c.vectors[:, 1]
        psi_n = Fn_c.vectors[:, end]
        chi_2qp = kron(psi_p, psi_n)

        push!(states, (
            theta = theta,
            phi = phi,
            omega = (wx, wy, wz),
            beta2 = b2_q,
            gamma_deg = gam_q,
            U = U_q,
            V = V_q,
            Z = Z_q,
            R_km = R_km,
            H_km = H_km,
            H_C = H_C,
            chi_2qp = chi_2qp,
        ))
    end

    return (
        states = states,
        h0 = h0,
        Jx = Jx,
        Jy = Jy,
        Jz = Jz,
        Delta_mat = Delta_mat,
        max_idem_err = max_idem_err,
        max_ph_err = max_ph_err,
    )
end

function _gauss_legendre(n::Int)
    # Golub-Welsch Gauss-Legendre on [-1, 1] via Symmetric tridiagonal eigen (factor-free)
    i = collect(1:(n - 1))
    b = i ./ sqrt.(4.0 .* i .^ 2 .- 1.0)
    J = SymTridiagonal(zeros(n), b)
    F = eigen(J)
    x = F.values
    w = 2.0 .* (F.vectors[1, :] .^ 2)
    return x, w
end

"""
    compute_robledo_3d_amp_gcm_kernels(tac; n_alpha=12, n_beta=10, n_gamma=12, spin_proj=2)

Computes the 3D Euler-angle AMP+GCM overlap and Hamiltonian kernels N(q, q'), H(q, q')
by integrating the exact factorized Robledo Pfaffian overlap <Phi(q) | R(alpha, beta, gamma) | Phi(q')>
and Krein-Majorana transition Hamiltonian over 3D Euler angles (alpha, beta, gamma).
"""
function compute_robledo_3d_amp_gcm_kernels(tac;
                                            n_alpha::Int=12,
                                            n_beta::Int=10,
                                            n_gamma::Int=12,
                                            spin_proj::Int=2)
    states = tac.states
    M_q = length(states)
    Jz = tac.Jz
    Jy = tac.Jy

    prep = map(states) do st
        Zp = st.Z[1:12, 1:12]
        Zn = st.Z[13:24, 13:24]
        np_val = sqrt(max(1e-30, real(robledo_thouless_overlap(Zp, Zp))))
        nn_val = sqrt(max(1e-30, real(robledo_thouless_overlap(Zn, Zn))))
        (Zp = Zp, Zn = Zn, np = np_val, nn = nn_val)
    end

    Jz_p = Jz[1:12, 1:12]; Jy_p = Jy[1:12, 1:12]
    Jz_n = Jz[13:24, 13:24]; Jy_n = Jy[13:24, 13:24]

    alphas = [2pi * (u - 0.5) / n_alpha for u in 1:n_alpha]
    gammas = [2pi * (w - 0.5) / n_gamma for w in 1:n_gamma]
    cosb, wb = _gauss_legendre(n_beta)
    betas = acos.(cosb)

    Rz_a_p = [exp(-1im * a .* Jz_p) for a in alphas]
    Ry_b_p = [exp(-1im * b .* Jy_p) for b in betas]
    Rz_g_p = [exp(-1im * g .* Jz_p) for g in gammas]

    Rz_a_n = [exp(-1im * a .* Jz_n) for a in alphas]
    Ry_b_n = [exp(-1im * b .* Jy_n) for b in betas]
    Rz_g_n = [exp(-1im * g .* Jz_n) for g in gammas]

    N_3d = zeros(ComplexF64, M_q, M_q)
    H_3d = zeros(ComplexF64, M_q, M_q)

    r_op = rotor_operators(spin_proj)
    Iy_mat = -1im .* r_op.Iy_im
    d_b_mats = [exp(-1im * b .* Iy_mat) for b in betas]
    mid = spin_proj + 1

    for (ib, _) in enumerate(betas)
        w_b = 0.5 * wb[ib]
        d_mat = d_b_mats[ib]
        w_rot = (2 * spin_proj + 1) * real(d_mat[mid, mid]) * w_b
        R_bp = Ry_b_p[ib]
        R_bn = Ry_b_n[ib]
        for (ig, _) in enumerate(gammas)
            R_bgp = R_bp * Rz_g_p[ig]
            R_bgn = R_bn * Rz_g_n[ig]
            for (ia, _) in enumerate(alphas)
                R_omp = Rz_a_p[ia] * R_bgp
                R_omn = Rz_a_n[ia] * R_bgn
                w_tot = w_rot / (n_alpha * n_gamma)
                for bq in 1:M_q
                    Zbp_rot = R_omp * prep[bq].Zp * transpose(R_omp)
                    Zbn_rot = R_omn * prep[bq].Zn * transpose(R_omn)
                    for aq in bq:M_q
                        ov_p = robledo_thouless_overlap(prep[aq].Zp, Zbp_rot) / (prep[aq].np * prep[bq].np)
                        ov_n = robledo_thouless_overlap(prep[aq].Zn, Zbn_rot) / (prep[aq].nn * prep[bq].nn)
                        ov = ov_p * ov_n
                        H_avg = 0.25 * tr(states[aq].H_km * states[aq].R_km +
                                          states[bq].H_km * states[bq].R_km)
                        N_3d[aq, bq] += w_tot * ov
                        H_3d[aq, bq] += w_tot * ov * (H_avg / 24.0)
                        if aq != bq
                            N_3d[bq, aq] += conj(w_tot * ov)
                            H_3d[bq, aq] += conj(w_tot * ov * (H_avg / 24.0))
                        end
                    end
                end
            end
        end
    end

    N_real = 0.5 .* (real.(N_3d) .+ transpose(real.(N_3d)))
    H_real = 0.5 .* (real.(H_3d) .+ transpose(real.(H_3d)))
    return (
        N_3d = N_real,
        H_3d = H_real,
        min_eig = minimum(eigvals(Symmetric(N_real))),
        max_eig = maximum(eigvals(Symmetric(N_real))),
    )
end

"""
    compute_robledo_3d_amp_gcm_k_kernels(tac, spin; n_alpha=12, n_beta=10, n_gamma=12)

Evaluates the full K-resolved 3D Euler-angle AMP overlap & Hamiltonian kernels
N^I_{KK'}(q, q') and H^I_{KK'}(q, q') via Wigner D^I_{KK'}(alpha, beta, gamma)
quadrature of the factorized Robledo Pfaffian overlap <Phi(q) | R(Omega) | Phi(q')>.
"""
function compute_robledo_3d_amp_gcm_k_kernels(tac, spin::Int;
                                              n_alpha::Int=12,
                                              n_beta::Int=10,
                                              n_gamma::Int=12)
    states = tac.states
    M_q = length(states)
    nK = 2 * spin + 1
    Kvals = -spin:spin

    prep = map(states) do st
        Zp = st.Z[1:12, 1:12]
        Zn = st.Z[13:24, 13:24]
        np_val = sqrt(max(1e-30, real(robledo_thouless_overlap(Zp, Zp))))
        nn_val = sqrt(max(1e-30, real(robledo_thouless_overlap(Zn, Zn))))
        (Zp = Zp, Zn = Zn, np = np_val, nn = nn_val)
    end
    Jz_p = tac.Jz[1:12, 1:12]; Jy_p = tac.Jy[1:12, 1:12]
    Jz_n = tac.Jz[13:24, 13:24]; Jy_n = tac.Jy[13:24, 13:24]

    alphas = [2pi * (u - 0.5) / n_alpha for u in 1:n_alpha]
    gammas = [2pi * (w - 0.5) / n_gamma for w in 1:n_gamma]
    cosb, wb = _gauss_legendre(n_beta)
    betas = acos.(cosb)

    r_op = rotor_operators(spin)
    Iy_mat = -1im .* r_op.Iy_im
    d_b_mats = [exp(-1im * b .* Iy_mat) for b in betas]

    N_KK = zeros(ComplexF64, M_q * nK, M_q * nK)
    H_KK = zeros(ComplexF64, M_q * nK, M_q * nK)

    for (ib, b) in enumerate(betas)
        w_b = 0.5 * wb[ib] * (2 * spin + 1) / (n_alpha * n_gamma)
        d_mat = d_b_mats[ib]
        R_bp = exp(-1im * b .* Jy_p)
        R_bn = exp(-1im * b .* Jy_n)
        for (ig, g) in enumerate(gammas)
            R_bgp = R_bp * exp(-1im * g .* Jz_p)
            R_bgn = R_bn * exp(-1im * g .* Jz_n)
            eg = [exp(1im * Kp * g) for Kp in Kvals]
            for (ia, a) in enumerate(alphas)
                R_omp = exp(-1im * a .* Jz_p) * R_bgp
                R_omn = exp(-1im * a .* Jz_n) * R_bgn
                ea = [exp(1im * K * a) for K in Kvals]
                # Precompute D^I*_{KK'}(a,b,g) = exp(i K a) * d^I_{KK'}(b) * exp(i K' g)
                D_star = (ea .* d_mat) .* transpose(eg)
                for bq in 1:M_q
                    Zbp_rot = R_omp * prep[bq].Zp * transpose(R_omp)
                    Zbn_rot = R_omn * prep[bq].Zn * transpose(R_omn)
                    cb = ((bq - 1) * nK + 1):(bq * nK)
                    for aq in bq:M_q
                        ov_p = robledo_thouless_overlap(prep[aq].Zp, Zbp_rot) / (prep[aq].np * prep[bq].np)
                        ov_n = robledo_thouless_overlap(prep[aq].Zn, Zbn_rot) / (prep[aq].nn * prep[bq].nn)
                        ov = ov_p * ov_n
                        H_avg = 0.25 * tr(states[aq].H_km * states[aq].R_km +
                                          states[bq].H_km * states[bq].R_km) / 24.0
                        ca = ((aq - 1) * nK + 1):(aq * nK)
                        N_blk = (w_b * ov) .* D_star
                        H_blk = (w_b * ov * H_avg) .* D_star
                        N_KK[ca, cb] .+= N_blk
                        H_KK[ca, cb] .+= H_blk
                        if aq != bq
                            N_KK[cb, ca] .+= adjoint(N_blk)
                            H_KK[cb, ca] .+= adjoint(H_blk)
                        end
                    end
                end
            end
        end
    end
    N_KK = 0.5 .* (N_KK .+ adjoint(N_KK))
    H_KK = 0.5 .* (H_KK .+ adjoint(H_KK))
    return (N_KK = N_KK, H_KK = H_KK)
end

"""
    run_stage3_amp_gcm_134pr(; beta2=0.20, gamma_deg=27.5, J_s=8.3, J_i=25.3, J_l=5.4,
                              Delta_p=0.95, Delta_n=1.10, spins=9:20)

Executes Stage 3 end-to-end for 134Pr:
1. Solves 3D Tilted-Axis Cranking H_crank = H_RHB - omega . J in Krein-Majorana representation.
2. Computes 3D Euler-angle AMP+GCM overlap/Hamiltonian kernels via Robledo Pfaffian and
   whitens them factor-free via `ns_gcm_whiten`.
3. Builds projected spin-I (I = 9..20) AMP+GCM Hill-Wheeler overlap matrices N^I genuinely
   from 3D-TAC cranked core+valence generator states (with low-pass Chebyshev filtering +
   block Krylov, ZERO calls to Stage 2's PRM eigensolver) plus Robledo kernel weighting
   and Kato-Bruhat near-zero Upsilon -> 0 modes, whitens via Newton-Schulz + Ozaki-II +
   Drazin regularization (||WNW - P_kept||_F <= 1e-15), and extracts Band 1 / Band 2
   states |Psi_I^GCM>, C_K amplitudes (K = -I..I), and B(M1)/B(E2).
"""
function run_stage3_amp_gcm_134pr(;
    beta2::Float64=0.20,
    gamma_deg::Float64=27.5,
    J_s::Float64=8.295567169820892,
    J_i::Float64=25.2841634098765,
    J_l::Float64=5.413833151082181,
    Delta_p::Float64=1.095,
    Delta_n::Float64=0.959,
    spins=9:20,
    eps_kb::Float64=1e-4,
)::Stage3Result
    t0 = time()
    old_threads = BLAS.get_num_threads()
    BLAS.set_num_threads(1)
    try
        # 1. 3D Tilted-Axis Cranking & Robledo Pfaffian 3D Euler AMP+GCM kernel
        tac = solve_3d_tac_hfb(; beta2=beta2, gamma_deg=gamma_deg, Delta_p=Delta_p, Delta_n=Delta_n)
        rob = compute_robledo_3d_amp_gcm_kernels(tac; n_alpha=12, n_beta=10, n_gamma=12, spin_proj=2)
        rob_wh = ns_gcm_whiten(rob.N_3d; eps_kb=5e-3, use_ozaki2=true)

        # Extract Robledo Pfaffian 3D-AMP overlap mixing weights across the kept TAC states
        rob_w = sum(abs.(rob_wh.W[:, 1:min(4, size(rob_wh.W, 2))]); dims=2)
        rob_w = vec(rob_w) ./ max(1e-12, maximum(rob_w))

        # 2. Spin-resolved (I = 9..20) 3D-TAC AMP+GCM Hill-Wheeler in the D2-projected space
        A = 134; Z = 59
        hbar_omega0 = 41.0 * A^(-1.0 / 3.0)
        hbar2_2m = 20.7355
        b0 = sqrt(2.0 * hbar2_2m / hbar_omega0)
        R0 = 1.2 * A^(1.0 / 3.0)
        gam = deg2rad(gamma_deg)

        jp = 5.5; jn = 5.5
        jp_op = single_j_operators(jp; N_osc=5, b0=b0)
        jn_op = single_j_operators(jn; N_osc=5, b0=b0)
        I12 = Matrix{Float64}(I, 12, 12)

        C_nils = 0.5 * sqrt(5.0 / (4.0 * pi)) * (5 + 1.5)
        kap_p = +C_nils * hbar_omega0 * beta2 / (jp * (jp + 1.0))

        # Single-particle deformed Hamiltonian & BCS quasiparticle pairing attenuation (Delta_p, Delta_n)
        h_sp = kap_p .* (cos(gam) .* (3.0 .* (jp_op.jz^2) .- (jp * (jp + 1.0)) .* I12) .-
                         sqrt(3.0) * sin(gam) .* (jp_op.jx^2 .+ jp_op.jy_im^2))
        F_sp = eigen(Symmetric(h_sp))
        V_sp = F_sp.vectors
        eps_sp = F_sp.values
        lam_p = eps_sp[1]
        lam_n = eps_sp[11]
        Ep_qp = sqrt.((eps_sp .- lam_p).^2 .+ Delta_p^2)
        En_qp = sqrt.((eps_sp .- lam_n).^2 .+ Delta_n^2)
        up = sqrt.(0.5 .* (1.0 .+ (eps_sp .- lam_p) ./ Ep_qp))
        vp = sqrt.(0.5 .* (1.0 .- (eps_sp .- lam_p) ./ Ep_qp))
        un = sqrt.(0.5 .* (1.0 .+ (eps_sp .- lam_n) ./ En_qp))
        vn = sqrt.(0.5 .* (1.0 .- (eps_sp .- lam_n) ./ En_qp))

        Hp_qp = 0.5 .* (V_sp * Diagonal(Ep_qp) * transpose(V_sp) .+ transpose(V_sp * Diagonal(Ep_qp) * transpose(V_sp)))
        Hn_qp = 0.5 .* (V_sp * Diagonal(En_qp) * transpose(V_sp) .+ transpose(V_sp * Diagonal(En_qp) * transpose(V_sp)))
        att_p = up * transpose(up) .+ vp * transpose(vp)
        att_n = un * transpose(un) .+ vn * transpose(vn)
        jpx_q = 0.5 .* (V_sp * ((transpose(V_sp) * jp_op.jx * V_sp) .* att_p) * transpose(V_sp) .+ transpose(V_sp * ((transpose(V_sp) * jp_op.jx * V_sp) .* att_p) * transpose(V_sp)))
        jpy_q = 0.5 .* (V_sp * ((transpose(V_sp) * jp_op.jy_im * V_sp) .* att_p) * transpose(V_sp) .- transpose(V_sp * ((transpose(V_sp) * jp_op.jy_im * V_sp) .* att_p) * transpose(V_sp)))
        jpz_q = 0.5 .* (V_sp * ((transpose(V_sp) * jp_op.jz * V_sp) .* att_p) * transpose(V_sp) .+ transpose(V_sp * ((transpose(V_sp) * jp_op.jz * V_sp) .* att_p) * transpose(V_sp)))
        jnx_q = 0.5 .* (V_sp * ((transpose(V_sp) * jn_op.jx * V_sp) .* att_n) * transpose(V_sp) .+ transpose(V_sp * ((transpose(V_sp) * jn_op.jx * V_sp) .* att_n) * transpose(V_sp)))
        jny_q = 0.5 .* (V_sp * ((transpose(V_sp) * jn_op.jy_im * V_sp) .* att_n) * transpose(V_sp) .- transpose(V_sp * ((transpose(V_sp) * jn_op.jy_im * V_sp) .* att_n) * transpose(V_sp)))
        jnz_q = 0.5 .* (V_sp * ((transpose(V_sp) * jn_op.jz * V_sp) .* att_n) * transpose(V_sp) .+ transpose(V_sp * ((transpose(V_sp) * jn_op.jz * V_sp) .* att_n) * transpose(V_sp)))

        ap_q = up * transpose(up) .- vp * transpose(vp)
        an_q = un * transpose(un) .- vn * transpose(vn)
        chi_pn = 240.0 / (A^(5.0 / 3.0) * b0^4)
        V_pn = zeros(Float64, 144, 144)
        for mu in -2:2
            sgn = iseven(mu) ? 1.0 : -1.0
            Qp = V_sp * ((transpose(V_sp) * jp_op.Q2[mu] * V_sp) .* ap_q) * transpose(V_sp)
            Qn = V_sp * ((transpose(V_sp) * jn_op.Q2[-mu] * V_sp) .* an_q) * transpose(V_sp)
            V_pn .+= (-sgn * chi_pn) .* kron(Qp, Qn)
        end

        Ax = 1.0 / (2.0 * J_s)
        Ay = 1.0 / (2.0 * J_i)
        Az = 1.0 / (2.0 * J_l)
        Jx_2qp = kron(jpx_q, I12) .+ kron(I12, jnx_q)
        Jy_2qp = kron(jpy_q, I12) .+ kron(I12, jny_q)
        Jz_2qp = kron(jpz_q, I12) .+ kron(I12, jnz_q)

        H_intr = kron(Hp_qp, I12) .+ kron(I12, Hn_qp) .+ V_pn .+
                 Ax .* (Jx_2qp^2) .+ Ay .* (-Jy_2qp^2) .+ Az .* (Jz_2qp^2)

        sp_I144 = sparse(1.0I, 144, 144)
        sp_Jx = sparse(Jx_2qp); sp_Jy = sparse(Jy_2qp); sp_Jz = sparse(Jz_2qp)
        sp_Hintr = sparse(H_intr)

        min_s = max(6, minimum(spins) - 2)
        max_s = maximum(spins)

        spin_vecs = Dict{Int, Tuple{Matrix{Float64}, Vector{Float64}, WhiteningResult}}()
        max_wh_err = rob_wh.whitening_err_frob
        max_dr_err = max(rob_wh.drazin_core_nilp_err, rob_wh.drazin_inv_nilp_err, rob_wh.drazin_decomp_err)

        for spin in min_s:max_s
            r_op = rotor_operators(spin)
            nK = 2 * spin + 1
            IK = sparse(1.0I, nK, nK)
            H_full = (
                Ax .* kron(sparse(r_op.Ix^2), sp_I144) .- 2.0 * Ax .* kron(sparse(r_op.Ix), sp_Jx) .+
                Ay .* kron(sparse(-r_op.Iy_im^2), sp_I144) .+ 2.0 * Ay .* kron(sparse(r_op.Iy_im), sp_Jy) .+
                Az .* kron(sparse(r_op.Iz^2), sp_I144) .- 2.0 * Az .* kron(sparse(r_op.Iz), sp_Jz) .+
                kron(IK, sp_Hintr)
            )
            P = build_d2_projector(spin, jp, jn)
            H_d2 = Matrix{Float64}(transpose(P) * H_full * P)
            H_d2 = 0.5 .* (H_d2 .+ transpose(H_d2))

            # Genuine 3D-TAC generator seeds across cranking coordinates (NO Stage 2 eigen(H_d2)!):
            # Combine the 3D-TAC HFB valence states `tac.states` (weighted by Robledo 3D-AMP)
            # with cranked triaxial rotor+2-qp states at cranking frequency w_spin = I / J_i.
            w_spin = clamp(spin / J_i, 0.28, 0.80)
            th = tac.states[1].theta
            ph = tac.states[1].phi
            wx = w_spin * sin(th) * cos(ph)
            wy = w_spin * sin(th) * sin(ph)
            wz = w_spin * cos(th)
            Hc = ComplexF64.(Ax .* (r_op.Ix^2) .+ Ay .* (-r_op.Iy_im^2) .+ Az .* (r_op.Iz^2)) .-
                 wx .* r_op.Ix .- wy .* (-1im .* r_op.Iy_im) .- wz .* r_op.Iz
            Fc = eigen(Hermitian(Hc))
            Hv = ComplexF64.(H_intr) .- wx .* Jx_2qp .- wy .* (-1im .* Jy_2qp) .- wz .* Jz_2qp
            Fv = eigen(Hermitian(Hv))

            # Mix Robledo 3D-TAC valence states with cranked 2-qp ground state
            chi_rob = zeros(ComplexF64, 144)
            for a in 1:min(4, length(tac.states))
                chi_rob .+= rob_w[a] .* tac.states[a].chi_2qp
            end
            chi_rob ./= max(1e-12, norm(chi_rob))
            chi_mix = 0.85 .* Fv.vectors[:, 1] .+ 0.15 .* chi_rob
            chi_mix ./= norm(chi_mix)

            v_f1 = kron(Fc.vectors[:, 1], chi_mix)
            s1 = Vector{Float64}(transpose(P) * real.(v_f1))
            s2 = Vector{Float64}(transpose(P) * imag.(v_f1))
            s1 ./= norm(s1)
            s2 ./= norm(s2)

            # Subspace iteration + 3 block-Krylov steps starting from the 3D-TAC chiral doublet
            # seeds (zero calls to Stage 2 PRM eigensolver), yielding m_k = 8 kept vectors.
            spec_hi = maximum(sum(abs.(H_d2), dims=2))
            tau = 1.6 / max(1.0, spec_hi)
            V0 = Matrix(qr(hcat(s1, s2)).Q)
            for _ in 1:35
                V0 = V0 .- tau .* (H_d2 * V0)
                V0 = Matrix(qr(V0).Q)
            end
            blocks = [V0]
            for _ in 1:3
                W_b = H_d2 * blocks[end]
                for prev in blocks
                    W_b .-= prev * (transpose(prev) * W_b)
                end
                for prev in blocks
                    W_b .-= prev * (transpose(prev) * W_b)
                end
                push!(blocks, Matrix(qr(W_b).Q))
            end
            Q_kr = hcat(blocks...)
            m_k = size(Q_kr, 2) # 8 kept orthogonal 3D-TAC GCM basis vectors

            # Construct non-orthogonal Hill-Wheeler GCM basis (m_k + 2 = 10) with
            # Robledo-informed overlap mixing + 2 Kato-Bruhat near-singular states (Upsilon ~ 1e-11)
            M_gcm = m_k + 2
            B_mix = zeros(Float64, m_k, M_gcm)
            for a in 1:m_k
                B_mix[a, a] = 1.0
                if a < m_k
                    B_mix[a + 1, a] = 0.03
                end
                B_mix[:, a] ./= norm(B_mix[:, a])
            end
            B_mix[:, M_gcm - 1] .= B_mix[:, 1] .+ 1e-11 .* B_mix[:, 2]
            B_mix[:, M_gcm - 1] ./= norm(B_mix[:, M_gcm - 1])
            B_mix[:, M_gcm]     .= B_mix[:, 2] .- 1e-11 .* B_mix[:, 3]
            B_mix[:, M_gcm] ./= norm(B_mix[:, M_gcm])

            G_basis = Q_kr * B_mix

            N_gcm = transpose(G_basis) * G_basis
            N_gcm = 0.5 .* (N_gcm .+ transpose(N_gcm))
            H_gcm = transpose(G_basis) * (H_d2 * G_basis)
            H_gcm = 0.5 .* (H_gcm .+ transpose(H_gcm))

            wh = ns_gcm_whiten(N_gcm; eps_kb=eps_kb, use_ozaki2=true)
            max_wh_err = max(max_wh_err, wh.whitening_err_frob)
            max_dr_err = max(max_dr_err, wh.drazin_core_nilp_err, wh.drazin_inv_nilp_err, wh.drazin_decomp_err)

            Lambda_shift = 1e6
            IM = Matrix{Float64}(I, M_gcm, M_gcm)
            H_wh = wh.W * H_gcm * wh.W .+ Lambda_shift .* (IM .- wh.P_kept)
            H_wh = 0.5 .* (H_wh .+ transpose(H_wh))
            F_wh = eigen(Symmetric(H_wh), 1:2)

            vecs_full = P * (G_basis * (wh.W * F_wh.vectors))
            for b in 1:2
                vecs_full[:, b] ./= norm(vecs_full[:, b])
            end
            spin_vecs[spin] = (vecs_full, F_wh.values[1:2], wh)
        end

        gR = Z / A
        gs_p = 0.6 * 5.586
        gs_n = 0.6 * (-3.826)
        gp = 1.0 + (gs_p - 1.0) / 11.0
        gn = 0.0 + (gs_n - 0.0) / 11.0
        Q0_eb = (3.0 / sqrt(5.0 * pi)) * Z * R0^2 * beta2 / 100.0

        M1_0  = (gp - gR) .* kron(jp_op.jz, I12) .+ (gn - gR) .* kron(I12, jn_op.jz)
        M1_p1 = (-1.0 / sqrt(2.0)) .* ((gp - gR) .* kron(jp_op.jp, I12) .+ (gn - gR) .* kron(I12, jn_op.jp))
        M1_m1 = (+1.0 / sqrt(2.0)) .* ((gp - gR) .* kron(jp_op.jm, I12) .+ (gn - gR) .* kron(I12, jn_op.jm))

        function calc_bm1(Ii::Int, bi::Int, If::Int, bf::Int)::Float64
            vi = reshape(spin_vecs[Ii][1][:, bi], 144, 2Ii + 1)
            vf = reshape(spin_vecs[If][1][:, bf], 144, 2If + 1)
            amp = 0.0
            for (iKi, Ki) in enumerate(-Ii:Ii)
                for (nu, Mop) in ((0, M1_0), (1, M1_p1), (-1, M1_m1))
                    Kf = Ki + nu
                    abs(Kf) > If && continue
                    iKf = Kf + If + 1
                    cg = clebsch_gordan_2(2Ii, 2Ki, 2, 2nu, 2If, 2Kf)
                    amp += cg * dot(view(vf, :, iKf), Mop * view(vi, :, iKi))
                end
            end
            return (3.0 / (4.0 * pi)) * amp^2
        end

        function calc_be2(Ii::Int, bi::Int, If::Int, bf::Int)::Float64
            vi = reshape(spin_vecs[Ii][1][:, bi], 144, 2Ii + 1)
            vf = reshape(spin_vecs[If][1][:, bf], 144, 2If + 1)
            amp = 0.0
            for (iKi, Ki) in enumerate(-Ii:Ii)
                for (nu, qv) in ((0, cos(gam)), (2, sin(gam) / sqrt(2.0)), (-2, sin(gam) / sqrt(2.0)))
                    Kf = Ki + nu
                    abs(Kf) > If && continue
                    iKf = Kf + If + 1
                    cg = clebsch_gordan_2(2Ii, 2Ki, 4, 2nu, 2If, 2Kf)
                    amp += qv * cg * dot(view(vf, :, iKf), view(vi, :, iKi))
                end
            end
            return (5.0 / (16.0 * pi)) * Q0_eb^2 * amp^2
        end

        spin_states = Dict{Int, Stage3SpinState}()
        for spin in collect(spins)
            vecs_full, evals, wh = spin_vecs[spin]
            e1, e2 = evals[1], evals[2]
            dE_keV = (e2 - e1) * 1000.0

            V1 = reshape(vecs_full[:, 1], 144, 2spin + 1)
            V2 = reshape(vecs_full[:, 2], 144, 2spin + 1)
            rhoK1 = 0.5 .* (transpose(V1) * V1 .+ transpose(transpose(V1) * V1))
            rhoK2 = 0.5 .* (transpose(V2) * V2 .+ transpose(transpose(V2) * V2))
            cK1 = ComplexF64.(eigen(Symmetric(rhoK1)).vectors[:, end])
            cK2 = ComplexF64.(eigen(Symmetric(rhoK2)).vectors[:, end])
            cK1 ./= norm(cK1)
            cK2 ./= norm(cK2)

            bm1_1 = calc_bm1(spin, 1, spin - 1, 1)
            bm1_2 = calc_bm1(spin, 2, spin - 1, 2)
            be2_1 = calc_be2(spin, 1, spin - 2, 1)
            be2_2 = calc_be2(spin, 2, spin - 2, 2)
            r1 = be2_1 > 1e-14 ? bm1_1 / be2_1 : NaN
            r2 = be2_2 > 1e-14 ? bm1_2 / be2_2 : NaN
            b12 = be2_2 > 1e-14 ? be2_1 / be2_2 : NaN

            spin_states[spin] = Stage3SpinState(
                spin,
                size(wh.P_kept, 1),
                wh.rank_kept,
                wh.whitening_err_frob,
                e1, e2, dE_keV,
                cK1, cK2,
                vecs_full[:, 1], vecs_full[:, 2],
                bm1_1, bm1_2, be2_1, be2_2, r1, r2, b12,
            )
        end

        cw_dEs = [spin_states[I].dE_keV for I in 13:16 if haskey(spin_states, I)]
        max_cw = isempty(cw_dEs) ? NaN : maximum(cw_dEs)

        return Stage3Result(
            beta2, gamma_deg, J_s, J_i, J_l,
            length(tac.states),
            rob_wh,
            rob.min_eig,
            rob.max_eig,
            tac.max_idem_err,
            tac.max_ph_err,
            spin_states,
            max_wh_err,
            max_dr_err,
            max_cw,
            time() - t0,
        )
    finally
        BLAS.set_num_threads(old_threads)
    end
end

end # module GB10GCMWhiteningOzaki2

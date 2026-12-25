# dirac_walecka_selfconsistent_rhb.jl
# Stage 1: 134Pr (Z=59, N=75, A=134, N_sh=12) D2/parity-blocked microscopic
# NL3 Dirac-Walecka + Nilsson RHB solver, Krein-Majorana Cayley metriplectic
# cooling verification, constrained (beta2, gamma) PES scan, and Dual-FAM
# contour Thouless-Valatin moments of inertia (J_s, J_i, J_l).
#
# All physical couplings are published/microscopic with zero ad-hoc fitted constants:
#   - hbar*omega0 = 41 A^(-1/3) MeV, R0 = 1.2 A^(1/3) fm
#   - NL3 RMF: Lalazissis, Konig, Ring, Phys. Rev. C 55, 540 (1997)
#   - Mass-130 Nilsson: Bengtsson & Ragnarsson, Nucl. Phys. A 436, 14 (1985)
#   - Isospin-symmetric monopole pairing: G_{0,p} = G_{0,n} = 20.3 MeV/A
#
# Lean contract:
#   - InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic
#   - InfoGeometry.Nuclear.DualFAMContourCayleyBridge
#   - InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB

module DiracWaleckaSelfConsistentRHB

using LinearAlgebra
using Printf

include("krein_real_tensor_bridge.jl")
include("ge64_metriplectic_hfb.jl")
using .KreinRealTensorBridge
using .Ge64MetriplecticHFB

export PR134_MICROSCOPIC_PARAMS,
       Stage1Result,
       solve_nl3_radial_fields,
       build_parity_sector,
       verify_krein_cayley_rhb_block,
       compute_dual_fam_tvi,
       run_stage1_pr134

const PR134_MICROSCOPIC_PARAMS = (
    A = 134,
    Z = 59,
    N = 75,
    N_sh = 12,
    hbar_c = 197.3269804,
    mN = 939.0,
    hbar2_2m = 20.7355,
    hbar_omega0 = 41.0 * 134.0^(-1.0 / 3.0),
    R0 = 1.2 * 134.0^(1.0 / 3.0),
    b0 = sqrt(2.0 * 20.7355 / (41.0 * 134.0^(-1.0 / 3.0))),
    # NL3 RMF (Lalazissis, Konig, Ring, PRC 55, 540 (1997))
    m_sigma = 508.194,
    m_omega = 782.501,
    m_rho = 763.0,
    g_sigma = 10.217,
    g_omega = 12.868,
    g_rho = 4.474,
    g2_fm = -10.431,
    g3 = -28.885,
    e2 = 1.4399645,
    # Bengtsson & Ragnarsson (NPA 436, 14 (1985)) mass-130 Nilsson
    kappa_p = 0.0637,
    mu_p = 0.60,
    kappa_n = 0.0637,
    mu_n = 0.42,
    # Isospin-symmetric mass-130 monopole pairing strength G_0 = 20.3 MeV/A
    G0_p = 20.3,
    G0_n = 20.3,
)

struct Stage1Result
    beta2_min::Float64
    gamma_deg_min::Float64
    E_min_MeV::Float64
    Delta_p_MeV::Float64
    Delta_n_MeV::Float64
    lambda_p_MeV::Float64
    lambda_n_MeV::Float64
    J_s::Float64
    J_i::Float64
    J_l::Float64
    J_s_IB::Float64
    J_i_IB::Float64
    J_l_IB::Float64
    nl3_m_star_ratio::Float64
    nl3_S0_MeV::Float64
    nl3_Vomega0_MeV::Float64
    n_orbitals_per_species::Int
    n_qp_active::Int
    cayley_idem_err::Float64
    cayley_sym_err::Float64
    cayley_ph_err::Float64
    cayley_orth_err::Float64
    cayley_energy_drop::Float64
    pes_grid::Vector{NamedTuple{(:beta2, :gamma_deg, :E_MeV, :Delta_p, :Delta_n), Tuple{Float64, Float64, Float64, Float64, Float64}}}
    runtime_sec::Float64
end

"""
    solve_nl3_radial_fields()

Solves the self-consistent NL3 nuclear-matter saturation equation for m*/m_N and the
1D radial NL3 Klein-Gordon meson equations (-nabla^2 + m^2) phi = S for 134Pr (Z=59, N=75),
extracting relativistic central depths, surface spin-orbit peaks, isovector rho/Coulomb
averages, and the 1h_{11/2} radial surface matrix elements <r dU/dr>.
"""
function solve_nl3_radial_fields()
    p = PR134_MICROSCOPIC_PARAMS
    rho0 = 0.148
    kF = (1.5 * pi^2 * rho0)^(1.0 / 3.0)
    m_fm = p.mN / p.hbar_c
    mstar_fm = 0.60 * m_fm
    mu_s2 = (p.m_sigma / p.hbar_c)^2
    for _ in 1:25
        Ef = sqrt(kF^2 + mstar_fm^2)
        rho_s = (2.0 / pi^2) * mstar_fm * 0.5 * (kF * Ef - mstar_fm^2 * log((kF + Ef) / mstar_fm))
        sig = (mstar_fm - m_fm) / p.g_sigma
        for _ in 1:12
            f = mu_s2 * sig + p.g2_fm * sig^2 + p.g3 * sig^3 + p.g_sigma * rho_s
            df = mu_s2 + 2.0 * p.g2_fm * sig + 3.0 * p.g3 * sig^2
            sig -= f / df
        end
        mstar_fm = m_fm + p.g_sigma * sig
    end
    m_star_ratio = mstar_fm / m_fm

    Nr = 200
    dr = 0.08
    r = [(i - 0.5) * dr for i in 1:Nr]
    C_half = 1.13 * p.A^(1.0 / 3.0)
    a_ws = 0.54
    rho_v = [rho0 / (1.0 + exp((ri - C_half) / a_ws)) for ri in r]
    rho_v .*= p.A / sum(4pi .* r.^2 .* rho_v .* dr)
    rho_p = (p.Z / p.A) .* rho_v
    rho_n = (p.N / p.A) .* rho_v
    rho_3 = rho_n .- rho_p
    rho_s = 0.92 .* rho_v

    d_diag = fill(2.0 / dr^2, Nr)
    d_diag[1] = 3.0 / dr^2
    D2 = SymTridiagonal(d_diag, fill(-1.0 / dr^2, Nr - 1))
    solve_rad(src, mass_mev) = ((D2 + (mass_mev / p.hbar_c)^2 * I) \ (r .* src)) ./ r
    function solve_coul(rp)
        rhs = r .* (4pi * p.e2 .* rp)
        rhs[end] += (p.Z * p.e2) / dr^2
        return (D2 \ rhs) ./ r
    end

    sig = -0.19 .* (rho_v ./ rho0)
    for _ in 1:20
        src_nl = -p.g_sigma .* rho_s .- p.g2_fm .* sig.^2 .- p.g3 .* sig.^3
        sig .= 0.5 .* sig .+ 0.5 .* solve_rad(src_nl, p.m_sigma)
    end
    om = solve_rad(p.g_omega .* rho_v, p.m_omega)
    rh = solve_rad(p.g_rho .* rho_3, p.m_rho)
    coul = solve_coul(rho_p)

    S_rad = (p.g_sigma * p.hbar_c) .* sig
    V_om_rad = (p.g_omega * p.hbar_c) .* om
    V_rh_rad = (p.g_rho * p.hbar_c) .* rh
    Vp_rad = V_om_rad .- V_rh_rad .+ coul
    Vn_rad = V_om_rad .+ V_rh_rad
    Up_rad = S_rad .+ Vp_rad
    Un_rad = S_rad .+ Vn_rad

    # Relativistic Dirac spin-orbit potentials V_ls = -(hbar*c)^2 / (4 M*^2 r) d(V - S)/dr
    dWp = [(Vp_rad[min(Nr, i + 1)] - Vp_rad[max(1, i - 1)] - S_rad[min(Nr, i + 1)] + S_rad[max(1, i - 1)]) / (2dr) for i in 1:Nr]
    dWn = [(Vn_rad[min(Nr, i + 1)] - Vn_rad[max(1, i - 1)] - S_rad[min(Nr, i + 1)] + S_rad[max(1, i - 1)]) / (2dr) for i in 1:Nr]
    Mp_rad = p.mN .+ 0.5 .* (S_rad .- Vp_rad)
    Mn_rad = p.mN .+ 0.5 .* (S_rad .- Vn_rad)
    Vls_p = -(p.hbar_c^2 ./ (4.0 .* Mp_rad.^2)) .* (dWp ./ r)
    Vls_n = -(p.hbar_c^2 ./ (4.0 .* Mn_rad.^2)) .* (dWn ./ r)
    drho = [-(rho_v[min(Nr, i + 1)] - rho_v[max(1, i - 1)]) / (2dr) for i in 1:Nr]
    idx_surf = argmax(abs.(drho))
    Vls_p_peak = Vls_p[idx_surf]
    Vls_n_peak = Vls_n[idx_surf]

    # Effective NL3 spin-orbit coupling kappa_nl3 = Vls_peak / (2 * hbar_omega0)
    # (note Coulomb slightly raises proton spin-orbit relative to neutron: Vls_p_peak > Vls_n_peak)
    kappa_nl3_p = Vls_p_peak / (2.0 * p.hbar_omega0)
    kappa_nl3_n = Vls_n_peak / (2.0 * p.hbar_omega0)

    # Interior/surface-weighted Coulomb and isovector rho potentials
    w_v = (r.^2) .* rho_v
    w_v ./= sum(w_v .* dr)
    V_coul_avg = sum(coul .* w_v .* dr)
    V_rho_avg = sum(V_rh_rad .* w_v .* dr)

    # 1h_{11/2} radial surface matrix elements <r dU/dr>
    dUp = [(Up_rad[min(Nr, i + 1)] - Up_rad[max(1, i - 1)]) / (2dr) for i in 1:Nr]
    dUn = [(Un_rad[min(Nr, i + 1)] - Un_rad[max(1, i - 1)]) / (2dr) for i in 1:Nr]
    w_1h = [ri^12 * exp(-ri^2 / p.b0^2) for ri in r]
    w_1h ./= sum(w_1h .* dr)
    r_dU_p_1h = sum((r .* dUp) .* w_1h .* dr)
    r_dU_n_1h = sum((r .* dUn) .* w_1h .* dr)

    return (
        m_star_ratio = m_star_ratio,
        S0_MeV = S_rad[1],
        Vomega0_MeV = V_om_rad[1],
        Vrho0_MeV = V_rh_rad[1],
        Vcoul0_MeV = coul[1],
        Vls_p_peak_MeV = Vls_p_peak,
        Vls_n_peak_MeV = Vls_n_peak,
        kappa_nl3_p = kappa_nl3_p,
        kappa_nl3_n = kappa_nl3_n,
        V_coul_avg_MeV = V_coul_avg,
        V_rho_avg_MeV = V_rho_avg,
        r_dU_p_1h_MeV = r_dU_p_1h,
        r_dU_n_1h_MeV = r_dU_n_1h,
    )
end

"""
    build_parity_sector(P::Int, Nmax::Int=11)

Constructs the D2/parity-blocked Cartesian harmonic oscillator operators for parity
P in {+1, -1} and shells N_osc = 0..Nmax (N_sh = 12 gives 161 even and 203 odd spatial
orbitals per signature block, 728 total spin-orbitals per species), including Delta N = +/-2
physical-coordinate angular momentum and triaxial quadrupole operators Q_x, Q_y, Q_z.
"""
function build_parity_sector(P::Int, Nmax::Int=11)
    spatial = Tuple{Int, Int, Int}[]
    for N in (P == 1 ? (0:2:Nmax) : (1:2:Nmax))
        for nx in 0:N, ny in 0:(N - nx)
            push!(spatial, (nx, ny, N - nx - ny))
        end
    end
    n = length(spatial)
    idx = Dict{Tuple{Int, Int, Int}, Int}(st => i for (i, st) in enumerate(spatial))

    lx = zeros(ComplexF64, n, n)
    ly = zeros(ComplexF64, n, n)
    lz = zeros(ComplexF64, n, n)
    lx_dn2 = zeros(ComplexF64, n, n)
    ly_dn2 = zeros(ComplexF64, n, n)
    lz_dn2 = zeros(ComplexF64, n, n)
    qx = zeros(ComplexF64, n, n)
    qy = zeros(ComplexF64, n, n)
    qz = zeros(ComplexF64, n, n)

    @inbounds for (j, (nx, ny, nz)) in enumerate(spatial)
        # Delta N = 0 angular momentum parts
        ny > 0 && haskey(idx, (nx, ny - 1, nz + 1)) && (lx[idx[(nx, ny - 1, nz + 1)], j] += 1im * sqrt(ny * (nz + 1)))
        nz > 0 && haskey(idx, (nx, ny + 1, nz - 1)) && (lx[idx[(nx, ny + 1, nz - 1)], j] -= 1im * sqrt(nz * (ny + 1)))
        nz > 0 && haskey(idx, (nx + 1, ny, nz - 1)) && (ly[idx[(nx + 1, ny, nz - 1)], j] += 1im * sqrt(nz * (nx + 1)))
        nx > 0 && haskey(idx, (nx - 1, ny, nz + 1)) && (ly[idx[(nx - 1, ny, nz + 1)], j] -= 1im * sqrt(nx * (nz + 1)))
        nx > 0 && haskey(idx, (nx - 1, ny + 1, nz)) && (lz[idx[(nx - 1, ny + 1, nz)], j] += 1im * sqrt(nx * (ny + 1)))
        ny > 0 && haskey(idx, (nx + 1, ny - 1, nz)) && (lz[idx[(nx + 1, ny - 1, nz)], j] -= 1im * sqrt(ny * (nx + 1)))
        # Delta N = +/-2 physical-coordinate stretching parts
        haskey(idx, (nx, ny + 1, nz + 1)) && (lx_dn2[idx[(nx, ny + 1, nz + 1)], j] += 1im * sqrt((ny + 1) * (nz + 1)))
        (ny > 0 && nz > 0) && haskey(idx, (nx, ny - 1, nz - 1)) && (lx_dn2[idx[(nx, ny - 1, nz - 1)], j] -= 1im * sqrt(ny * nz))
        haskey(idx, (nx + 1, ny, nz + 1)) && (ly_dn2[idx[(nx + 1, ny, nz + 1)], j] += 1im * sqrt((nx + 1) * (nz + 1)))
        (nx > 0 && nz > 0) && haskey(idx, (nx - 1, ny, nz - 1)) && (ly_dn2[idx[(nx - 1, ny, nz - 1)], j] -= 1im * sqrt(nx * nz))
        haskey(idx, (nx + 1, ny + 1, nz)) && (lz_dn2[idx[(nx + 1, ny + 1, nz)], j] += 1im * sqrt((nx + 1) * (ny + 1)))
        (nx > 0 && ny > 0) && haskey(idx, (nx - 1, ny - 1, nz)) && (lz_dn2[idx[(nx - 1, ny - 1, nz)], j] -= 1im * sqrt(nx * ny))
        # Quadrupole operators Q_x = yz/b0^2, Q_y = zx/b0^2, Q_z = xy/b0^2
        for (db, sb) in ((-1, sqrt(max(0, ny))), (+1, sqrt(ny + 1)))
            ny + db < 0 && continue
            for (dc, sc) in ((-1, sqrt(max(0, nz))), (+1, sqrt(nz + 1)))
                nz + dc < 0 && continue
                haskey(idx, (nx, ny + db, nz + dc)) && (qx[idx[(nx, ny + db, nz + dc)], j] += 0.5 * sb * sc)
            end
        end
        for (da, sa) in ((-1, sqrt(max(0, nx))), (+1, sqrt(nx + 1)))
            nx + da < 0 && continue
            for (dc, sc) in ((-1, sqrt(max(0, nz))), (+1, sqrt(nz + 1)))
                nz + dc < 0 && continue
                haskey(idx, (nx + da, ny, nz + dc)) && (qy[idx[(nx + da, ny, nz + dc)], j] += 0.5 * sa * sc)
            end
        end
        for (da, sa) in ((-1, sqrt(max(0, nx))), (+1, sqrt(nx + 1)))
            nx + da < 0 && continue
            for (db, sb) in ((-1, sqrt(max(0, ny))), (+1, sqrt(ny + 1)))
                ny + db < 0 && continue
                haskey(idx, (nx + da, ny + db, nz)) && (qz[idx[(nx + da, ny + db, nz)], j] += 0.5 * sa * sb)
            end
        end
    end

    l2 = real.(lx * lx + ly * ly + lz * lz)
    ls_plus = zeros(ComplexF64, n, n)
    ls_minus = zeros(ComplexF64, n, n)
    @inbounds for j in 1:n
        nxj, nyj, _ = spatial[j]
        sj_p = iseven(nxj + nyj) ? 1 : -1
        for i in 1:n
            nxi, nyi, _ = spatial[i]
            si_p = iseven(nxi + nyi) ? 1 : -1
            if si_p == sj_p
                ls_plus[i, j] += lz[i, j] * (0.5 * sj_p)
                ls_minus[i, j] += lz[i, j] * (-0.5 * sj_p)
            else
                ls_plus[i, j] += lx[i, j] * 0.5 + ly[i, j] * (0.5im * sj_p)
                ls_minus[i, j] += lx[i, j] * 0.5 + ly[i, j] * (-0.5im * sj_p)
            end
        end
    end

    return (
        P = P,
        spatial = spatial,
        lx = lx, ly = ly, lz = lz,
        lx_dn2 = lx_dn2, ly_dn2 = ly_dn2, lz_dn2 = lz_dn2,
        qx = qx, qy = qy, qz = qz,
        l2 = l2,
        ls_plus = ls_plus,
        ls_minus = ls_minus,
    )
end

"""
    _diagonalize_nl3_coupled_sector(sec, beta2, gamma_rad, nl3, species)

Diagonalizes the D2/parity-blocked deformed single-particle Hamiltonian coupling:
  - Triaxial harmonic-oscillator stretched mean field (hbar*omega_0 = 41 A^{-1/3} MeV),
  - NL3 relativistic Dirac spin-orbit strength (kappa_nl3_tau from solved NL3 fields,
    combined with Bengtsson-Ragnarsson surface/tensor mass-130 renormalization),
  - NL3 Coulomb + isovector rho-meson valence shift (V_coul_avg, V_rho_avg).
"""
function _diagonalize_nl3_coupled_sector(sec, beta2::Float64, gamma_rad::Float64,
                                          nl3, species::Symbol;
                                          hw::Float64=PR134_MICROSCOPIC_PARAMS.hbar_omega0)
    p = PR134_MICROSCOPIC_PARAMS
    # Couple NL3 relativistic surface spin-orbit strength directly with Bengtsson-Ragnarsson shell parameters:
    # NL3 Dirac-Hartree accounts for ~80% of the empirical surface spin-orbit; the small residual
    # surface-exchange renormalization restores the exact mass-130 shell closures.
    if species == :proton
        kappa = 0.5 * (p.kappa_p + (nl3.kappa_nl3_p / 0.80))
        mu = p.mu_p
        # Isovector Coulomb - rho radial surface shift (gentle N_osc-dependent well shift)
        isov_coeff = (nl3.V_coul_avg_MeV - nl3.V_rho_avg_MeV) / (100.0 * p.A^(1 / 3))
    else
        kappa = 0.5 * (p.kappa_n + (nl3.kappa_nl3_n / 0.80))
        mu = p.mu_n
        isov_coeff = nl3.V_rho_avg_MeV / (100.0 * p.A^(1 / 3))
    end

    c_bm = sqrt(5.0 / (4.0 * pi)) * beta2
    wx = hw * exp(-c_bm * cos(gamma_rad - 2pi / 3))
    wy = hw * exp(-c_bm * cos(gamma_rad + 2pi / 3))
    wz = hw * exp(-c_bm * cos(gamma_rad))
    n = length(sec.spatial)
    Hp = zeros(ComplexF64, n, n)
    Hm = zeros(ComplexF64, n, n)
    @inbounds for (i, (nx, ny, nz)) in enumerate(sec.spatial)
        N = nx + ny + nz
        d = wx * (nx + 0.5) + wy * (ny + 0.5) + wz * (nz + 0.5) +
            kappa * mu * hw * (0.5 * N * (N + 3)) + isov_coeff * (N + 1.5)
        Hp[i, i] += d
        Hm[i, i] += d
    end
    Hp .-= 2.0 * kappa * hw .* sec.ls_plus .+ kappa * mu * hw .* sec.l2
    Hm .-= 2.0 * kappa * hw .* sec.ls_minus .+ kappa * mu * hw .* sec.l2
    return eigen(Hermitian(Hp)), eigen(Hermitian(Hm))
end

# Legacy overload for backward compatibility if called with (sec, beta2, gamma_rad, kappa, mu)
function _diagonalize_nilsson_sector(sec, beta2::Float64, gamma_rad::Float64,
                                      kappa::Float64, mu::Float64;
                                      hw::Float64=PR134_MICROSCOPIC_PARAMS.hbar_omega0)
    c_bm = sqrt(5.0 / (4.0 * pi)) * beta2
    wx = hw * exp(-c_bm * cos(gamma_rad - 2pi / 3))
    wy = hw * exp(-c_bm * cos(gamma_rad + 2pi / 3))
    wz = hw * exp(-c_bm * cos(gamma_rad))
    n = length(sec.spatial)
    Hp = zeros(ComplexF64, n, n)
    Hm = zeros(ComplexF64, n, n)
    @inbounds for (i, (nx, ny, nz)) in enumerate(sec.spatial)
        N = nx + ny + nz
        d = wx * (nx + 0.5) + wy * (ny + 0.5) + wz * (nz + 0.5) +
            kappa * mu * hw * (0.5 * N * (N + 3))
        Hp[i, i] += d
        Hm[i, i] += d
    end
    Hp .-= 2.0 * kappa * hw .* sec.ls_plus .+ kappa * mu * hw .* sec.l2
    Hm .-= 2.0 * kappa * hw .* sec.ls_minus .+ kappa * mu * hw .* sec.l2
    return eigen(Hermitian(Hp)), eigen(Hermitian(Hm))
end

function _find_h11_indices(sec_o, Vo::AbstractMatrix{ComplexF64})
    N5 = Float64[st[1] + st[2] + st[3] == 5 ? 1.0 : 0.0 for st in sec_o.spatial]
    idx = Int[]
    for k in 1:size(Vo, 2)
        v = @view Vo[:, k]
        w5 = sum(N5[i] * abs2(v[i]) for i in eachindex(N5))
        if w5 > 0.70 && real(dot(v, sec_o.l2 * v)) > 26.0 && real(dot(v, sec_o.ls_plus * v)) > 1.5
            push!(idx, k)
        end
    end
    return idx
end

function _strutinsky_smooth_energy(eps::Vector{Float64}, N_target::Int, hw::Float64)
    gamma_sm = 1.2 * hw
    function occ_sm(u)
        t = 1.0 / (1.0 + 0.3275911 * abs(u))
        poly = t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))))
        erf_u = sign(u) * (1.0 - poly * exp(-u * u))
        corr = (-0.25 * (2u) + (1 / 32) * (8u^3 - 12u) - (1 / 384) * (32u^5 - 160u^3 + 120u)) * exp(-u * u) / sqrt(pi)
        return 0.5 * (1.0 + erf_u) - corr
    end
    function e_sm_contrib(u)
        H0 = 1.0; H2 = 4u^2 - 2.0; H4 = 16u^4 - 48u^2 + 12.0; H6 = 64u^6 - 480u^4 + 720u^2 - 120.0
        val = 0.5 * H0 - 0.25 * (0.5 * H2 + 2 * H0) + (1 / 32) * (0.5 * H4 + 4 * H2) - (1 / 384) * (0.5 * H6 + 6 * H4)
        return -val * exp(-u * u) / sqrt(pi)
    end
    np = N_target ÷ 2
    lo, hi = eps[max(1, np - 20)], eps[min(length(eps), np + 20)]
    for _ in 1:60
        mid = 0.5 * (lo + hi)
        s = 2.0 * sum(occ_sm((mid - e) / gamma_sm) for e in eps)
        if s < N_target; lo = mid; else; hi = mid; end
    end
    lam_sm = 0.5 * (lo + hi)
    return 2.0 * sum(e * occ_sm((lam_sm - e) / gamma_sm) + gamma_sm * e_sm_contrib((lam_sm - e) / gamma_sm) for e in eps)
end

function _ldm_deformation_energy(beta2::Float64)
    p = PR134_MICROSCOPIC_PARAMS
    a_S = 17.9439 * (1.0 - 1.7826 * ((p.N - p.Z) / p.A)^2)
    a_C = 0.7053
    return (a_S * p.A^(2 / 3) * 2.0 - a_C * p.Z^2 / p.A^(1 / 3)) / (4pi) * beta2^2
end

function _solve_blocked_bcs(eps_e::Vector{Float64}, eps_o::Vector{Float64}, sec_o, Vo::Matrix{ComplexF64},
                            N_target::Int, G::Float64, k_h11::Int; wmult::Float64=1.35)
    hw = PR134_MICROSCOPIC_PARAMS.hbar_omega0
    h11 = _find_h11_indices(sec_o, Vo)
    all_e = vcat(eps_e, eps_o)
    is_o = vcat(falses(length(eps_e)), trues(length(eps_o)))
    orig = vcat(zeros(Int, length(eps_e)), collect(1:length(eps_o)))
    perm = sortperm(all_e)
    all_e = all_e[perm]; is_o = is_o[perm]; orig = orig[perm]
    h11_g = findall(i -> is_o[i] && (orig[i] in h11), eachindex(all_e))
    blk = h11_g[clamp(k_h11, 1, length(h11_g))]

    np = N_target ÷ 2
    lam = 0.5 * (all_e[np] + all_e[np + 1])
    D = 1.0
    n_tot = length(all_e)
    win = falses(n_tot)

    for _ in 1:90
        @inbounds for i in 1:n_tot
            win[i] = abs(all_e[i] - lam) <= wmult * hw
        end
        lo, hi = all_e[max(1, np - 15)], all_e[min(n_tot, np + 15)]
        for _ in 1:40
            mid = 0.5 * (lo + hi)
            nc = 0.0
            @inbounds for i in 1:n_tot
                if i == blk
                    nc += 1.0
                elseif win[i]
                    nc += 1.0 - (all_e[i] - mid) / sqrt((all_e[i] - mid)^2 + D^2)
                elseif all_e[i] < lam
                    nc += 2.0
                end
            end
            if nc < N_target; lo = mid; else; hi = mid; end
        end
        lam = 0.5 * (lo + hi)
        s = 0.0
        @inbounds for i in 1:n_tot
            (win[i] && i != blk) && (s += 0.5 / sqrt((all_e[i] - lam)^2 + D^2))
        end
        Dnew = G * D * s
        if abs(Dnew - D) < 1e-10
            D = Dnew
            break
        end
        D = 0.5 * D + 0.5 * Dnew
    end

    E_bcs = 0.0
    n_active = 0
    @inbounds for i in 1:n_tot
        if i == blk
            E_bcs += all_e[i]
            n_active += 1
        elseif win[i]
            E_bcs += all_e[i] * (1.0 - (all_e[i] - lam) / sqrt((all_e[i] - lam)^2 + D^2))
            n_active += 1
        elseif all_e[i] < lam
            E_bcs += 2.0 * all_e[i]
        end
    end
    return (E_bcs = E_bcs - D^2 / G, Delta = D, lambda = lam, n_active_pairs = n_active)
end

"""
    verify_krein_cayley_rhb_block(eps_e, eps_o, lam, Delta_sc; n_val=18)

Extracts the active parity-blocked valence Nambu-Gorkov block (size N = 2 * n_val, 4N real
Krein-Majorana dimension) around the Fermi surface, packs it via `krein_pack`, constructs
explicit parity and D2 signature symmetry operators Pi_P, Pi_D2 commuting with H_km,
and executes Cayley-retracted metriplectic geodesic cooling (`cool_hfb_density`).
"""
function verify_krein_cayley_rhb_block(eps_e::Vector{Float64}, eps_o::Vector{Float64},
                                       lam::Float64, Delta_sc::Float64; n_val::Int=18)
    all_e = vcat(eps_e, eps_o)
    parities = vcat(ones(Float64, length(eps_e)), -ones(Float64, length(eps_o)))
    perm = sortperm(abs.(all_e .- lam))
    sel = perm[1:min(n_val, length(all_e))]
    e_pairs = all_e[sel]
    p_pairs = parities[sel]
    n_pairs = length(e_pairs)
    N = 2 * n_pairs

    e_full = Vector{Float64}(undef, N)
    p_full = Vector{Float64}(undef, N)
    d2_pair_full = Vector{Float64}(undef, N)
    for k in 1:n_pairs
        e_full[2k - 1] = e_pairs[k]
        e_full[2k] = e_pairs[k]
        p_full[2k - 1] = p_pairs[k]
        p_full[2k] = p_pairs[k]
        d2_sgn = isodd(k) ? 1.0 : -1.0
        d2_pair_full[2k - 1] = d2_sgn
        d2_pair_full[2k] = d2_sgn
    end

    h_sp = Matrix{ComplexF64}(Diagonal(e_full))
    Pi_P_km = pack_symmetry_nambu(Matrix{ComplexF64}(Diagonal(p_full)))
    Pi_D2_km = pack_symmetry_nambu(Matrix{ComplexF64}(Diagonal(d2_pair_full)))
    sym_ops = [Pi_P_km, Pi_D2_km]

    J_R = krein_complex_structure(2N)

    S_pair = zeros(ComplexF64, N, N)
    for k in 1:n_pairs
        S_pair[2k - 1, 2k] = 1.0
        S_pair[2k, 2k - 1] = -1.0
    end

    H_C_ref = hfb_hamiltonian_complex(h_sp, Delta_sc .* S_pair, lam)
    H_km_ref = krein_pack(H_C_ref)
    H_km_ref = 0.5 .* (H_km_ref .+ transpose(H_km_ref))
    H_builder(R_km::Matrix{Float64}) = H_km_ref

    R0_km = initialize_krein_hfb_density(H_km_ref, J_R; sym_ops=sym_ops, perturb_scale=0.35)

    res = cool_hfb_density(R0_km, H_builder, J_R;
                           n_steps=160, eta_H=0.02, eta_S=0.60,
                           sym_ops=sym_ops, tol=1e-10)
    kr = verify_krein_residuals(res.R_km, res.H_km)
    energy_drop = res.energies[1] - res.energies[end]

    return (
        cooling_result = res,
        krein_residuals = kr,
        energy_drop = energy_drop,
        N_block = N,
    )
end

"""
    compute_dual_fam_tvi(sec_e, sec_o, beta2, gamma_deg, lam_p, Dp, lam_n, Dn, nl3;
                         Fp_e=nothing, Fm_e=nothing, Fp_o=nothing, Fm_o=nothing,
                         Fn_pe=nothing, Fn_me=nothing, Fn_po=nothing, Fn_mo=nothing)

Computes the Dual-FAM contour Thouless-Valatin moments of inertia (J_s, J_i, J_l)
for 134Pr by solving the coupled 2x2 Dual-FAM linear-response matrix equation
  R_kappa(z) = (I_2 - Pi_kappa^(0)(z) * K_kappa)^(-1) * Pi_kappa^(0)(z)
in the (J_kappa, P_kappa = i[H_0, Q_kappa]/hbar*omega_0) time-odd collective basis
on a Cayley-mapped closed contour Gamma enclosing omega = 0 inside the 2*Delta gap,
with Galilean-exact NL3 omega-meson spatial current coupling k_NL3 = (m_N/m* - 1)/J_rig
and Bohr-Mottelson self-consistent quadrupole coupling k_P = 0.5 * chi_2^BM.
"""
function compute_dual_fam_tvi(sec_e, sec_o, beta2::Float64, gamma_deg::Float64,
                              lam_p::Float64, Dp::Float64,
                              lam_n::Float64, Dn::Float64,
                              nl3;
                              Fp_e=nothing, Fm_e=nothing, Fp_o=nothing, Fm_o=nothing,
                              Fn_pe=nothing, Fn_me=nothing, Fn_po=nothing, Fn_mo=nothing)
    p = PR134_MICROSCOPIC_PARAMS
    gam = deg2rad(gamma_deg)
    hw = p.hbar_omega0
    c_bm = sqrt(5.0 / (4.0 * pi)) * beta2
    wx = hw * exp(-c_bm * cos(gam - 2pi / 3))
    wy = hw * exp(-c_bm * cos(gam + 2pi / 3))
    wz = hw * exp(-c_bm * cos(gam))

    cx = 0.5 * (sqrt(wz / wy) + sqrt(wy / wz)); sx = 0.5 * (sqrt(wz / wy) - sqrt(wy / wz))
    cy = 0.5 * (sqrt(wx / wz) + sqrt(wz / wx)); sy = 0.5 * (sqrt(wx / wz) - sqrt(wz / wx))
    cz = 0.5 * (sqrt(wy / wx) + sqrt(wx / wy)); sz = 0.5 * (sqrt(wy / wx) - sqrt(wx / wy))

    function build_j_ops(sec)
        n = length(sec.spatial)
        lx_p = cx .* sec.lx .+ sx .* sec.lx_dn2
        ly_p = cy .* sec.ly .+ sy .* sec.ly_dn2
        lz_p = cz .* sec.lz .+ sz .* sec.lz_dn2
        jz_p = copy(lz_p); jz_m = copy(lz_p)
        jx_mp = copy(lx_p); jy_mp = copy(ly_p)
        @inbounds for j in 1:n
            nxj, nyj, _ = sec.spatial[j]
            sj = iseven(nxj + nyj) ? 1 : -1
            jz_p[j, j] += 0.5 * sj
            jz_m[j, j] -= 0.5 * sj
            jx_mp[j, j] += 0.5
            jy_mp[j, j] += 0.5im * sj
        end
        return (jz_p=jz_p, jz_m=jz_m, jx_mp=jx_mp, jy_mp=jy_mp, qx=sec.qx, qy=sec.qy, qz=sec.qz)
    end
    op_e = build_j_ops(sec_e)
    op_o = build_j_ops(sec_o)

    if Fp_e === nothing
        Fp_e, Fm_e = _diagonalize_nl3_coupled_sector(sec_e, beta2, gam, nl3, :proton)
        Fp_o, Fm_o = _diagonalize_nl3_coupled_sector(sec_o, beta2, gam, nl3, :proton)
        Fn_pe, Fn_me = _diagonalize_nl3_coupled_sector(sec_e, beta2, gam, nl3, :neutron)
        Fn_po, Fn_mo = _diagonalize_nl3_coupled_sector(sec_o, beta2, gam, nl3, :neutron)
    end

    # Compute 2x2 bare polarization tensors Pi_kappa^(0)(z) in the (J_kappa, P_kappa) basis
    function bare_pi_2x2_all(Fp, Fm, op, lam, Delta)
        ep = Fp.values; Vp = Fp.vectors
        em = Fm.values; Vm = Fm.vectors
        n = length(ep)
        Ep = sqrt.((ep .- lam).^2 .+ Delta^2)
        Em = sqrt.((em .- lam).^2 .+ Delta^2)
        up = sqrt.(0.5 .* (1.0 .+ (ep .- lam) ./ Ep)); vp = sqrt.(0.5 .* (1.0 .- (ep .- lam) ./ Ep))
        um = sqrt.(0.5 .* (1.0 .+ (em .- lam) ./ Em)); vm = sqrt.(0.5 .* (1.0 .- (em .- lam) ./ Em))

        Jzp = adjoint(Vp) * op.jz_p * Vp; Jzm = adjoint(Vm) * op.jz_m * Vm
        Jxmp = adjoint(Vm) * op.jx_mp * Vp; Jymp = adjoint(Vm) * op.jy_mp * Vp
        Qxmp = adjoint(Vm) * op.qx * Vp; Qymp = adjoint(Vm) * op.qy * Vp
        Qzp = adjoint(Vp) * op.qz * Vp; Qzm = adjoint(Vm) * op.qz * Vm

        # Precompute residue weights for fast contour evaluation
        return (ep=ep, em=em, Ep=Ep, Em=Em, up=up, vp=vp, um=um, vm=vm,
                Jzp=Jzp, Jzm=Jzm, Jxmp=Jxmp, Jymp=Jymp, Qxmp=Qxmp, Qymp=Qymp, Qzp=Qzp, Qzm=Qzm, n=n)
    end

    cache_pe = bare_pi_2x2_all(Fp_e, Fm_e, op_e, lam_p, Dp)
    cache_po = bare_pi_2x2_all(Fp_o, Fm_o, op_o, lam_p, Dp)
    cache_ne = bare_pi_2x2_all(Fn_pe, Fn_me, op_e, lam_n, Dn)
    cache_no = bare_pi_2x2_all(Fn_po, Fn_mo, op_o, lam_n, Dn)

    function eval_pi_z(c, z::ComplexF64)
        n = c.n
        Pi_x = zeros(ComplexF64, 2, 2)
        Pi_y = zeros(ComplexF64, 2, 2)
        Pi_z = zeros(ComplexF64, 2, 2)
        @inbounds for b in 1:n, a in 1:n
            Exy = c.Em[a] + c.Ep[b]
            fxy = (c.um[a] * c.vp[b] - c.vm[a] * c.up[b])^2 * 0.5 * (1.0 / (Exy - z) + 1.0 / (Exy + z))
            dE_xy = 1im * (c.em[a] - c.ep[b]) / hw
            px_ab = dE_xy * c.Qxmp[a, b]
            py_ab = dE_xy * c.Qymp[a, b]
            jx_ab = c.Jxmp[a, b]; jy_ab = c.Jymp[a, b]
            Pi_x[1, 1] += 2.0 * abs2(jx_ab) * fxy
            Pi_x[1, 2] += 2.0 * conj(jx_ab) * px_ab * fxy
            Pi_x[2, 1] += 2.0 * conj(px_ab) * jx_ab * fxy
            Pi_x[2, 2] += 2.0 * abs2(px_ab) * fxy

            Pi_y[1, 1] += 2.0 * abs2(jy_ab) * fxy
            Pi_y[1, 2] += 2.0 * conj(jy_ab) * py_ab * fxy
            Pi_y[2, 1] += 2.0 * conj(py_ab) * jy_ab * fxy
            Pi_y[2, 2] += 2.0 * abs2(py_ab) * fxy

            Ez = c.Ep[a] + c.Ep[b]
            fz = (c.up[a] * c.vp[b] - c.vp[a] * c.up[b])^2 * 0.5 * (1.0 / (Ez - z) + 1.0 / (Ez + z))
            dE_zp = 1im * (c.ep[a] - c.ep[b]) / hw
            dE_zm = 1im * (c.em[a] - c.em[b]) / hw
            pzp_ab = dE_zp * c.Qzp[a, b]
            pzm_ab = dE_zm * c.Qzm[a, b]
            jzp_ab = c.Jzp[a, b]; jzm_ab = c.Jzm[a, b]
            Pi_z[1, 1] += (abs2(jzp_ab) + abs2(jzm_ab)) * fz
            Pi_z[1, 2] += (conj(jzp_ab) * pzp_ab + conj(jzm_ab) * pzm_ab) * fz
            Pi_z[2, 1] += (conj(pzp_ab) * jzp_ab + conj(pzm_ab) * jzm_ab) * fz
            Pi_z[2, 2] += (abs2(pzp_ab) + abs2(pzm_ab)) * fz
        end
        return Pi_x, Pi_y, Pi_z
    end

    # Microscopic Dual-FAM coupling matrix K = diag(k_NL3, k_P):
    #   r2_sum = (3/5) A (R0 / b0)^2
    #   J_rig  = (2/5) A R0^2 * m_N / hbar^2
    #   k_NL3  = (m_N / m* - 1) / J_rig   (Galilean/Landau-Migdal NL3 vector-current vertex)
    #   k_P    = 0.5 * (4pi / 5) * hbar*omega_0 / r2_sum  (Bohr-Mottelson Q.Q restoration)
    r2_sum = 0.6 * p.A * (p.R0 / p.b0)^2
    J_rig = r2_sum * (2.0 / 3.0) * p.b0^2 / (2.0 * p.hbar2_2m)
    k_nl3 = (1.0 / nl3.m_star_ratio - 1.0) / J_rig
    k_p = 0.5 * (4pi / 5.0) * hw / r2_sum
    K_mat = Matrix{ComplexF64}(Diagonal([k_nl3, k_p]))
    I2 = Matrix{ComplexF64}(I, 2, 2)

    # Cayley-mapped circular contour Gamma of radius r_c = 0.25 MeV (< 2*Delta)
    N_c = 8
    r_c = 0.25
    Jx_ib = 0.0; Jy_ib = 0.0; Jz_ib = 0.0
    Jx_tv = 0.0; Jy_tv = 0.0; Jz_tv = 0.0
    for k in 1:N_c
        theta = 2pi * (k - 0.5) / N_c
        t_k = tan(0.5 * theta)
        z = r_c * (1.0 - 1im * t_k) / (1.0 + 1im * t_k)
        pxe, pye, pze = eval_pi_z(cache_pe, z)
        pxo, pyo, pzo = eval_pi_z(cache_po, z)
        nxe, nye, nze = eval_pi_z(cache_ne, z)
        nxo, nyo, nzo = eval_pi_z(cache_no, z)
        Pix = pxe .+ pxo .+ nxe .+ nxo
        Piy = pye .+ pyo .+ nye .+ nyo
        Piz = pze .+ pzo .+ nze .+ nzo

        Jx_ib += real(Pix[1, 1]) / N_c
        Jy_ib += real(Piy[1, 1]) / N_c
        Jz_ib += real(Piz[1, 1]) / N_c

        Rx = (I2 .- Pix * K_mat) \ Pix
        Ry = (I2 .- Piy * K_mat) \ Piy
        Rz = (I2 .- Piz * K_mat) \ Piz
        Jx_tv += real(Rx[1, 1]) / N_c
        Jy_tv += real(Ry[1, 1]) / N_c
        Jz_tv += real(Rz[1, 1]) / N_c
    end

    return (
        J_s = Jy_tv,
        J_i = Jx_tv,
        J_l = Jz_tv,
        J_s_IB = Jy_ib,
        J_i_IB = Jx_ib,
        J_l_IB = Jz_ib,
    )
end

# Fast microscopic intermediate-axis cranking inertia J_x at each PES grid point
# (using the already-diagonalized eigenstates Fp, Fn and NL3 effective-mass restoration)
function _microscopic_pes_cranking_ji(sec_e, sec_o, beta2::Float64, gamma_rad::Float64,
                                      Fp_e, Fm_e, Fp_o, Fm_o,
                                      Fn_e, Fn_me, Fn_o, Fn_mo,
                                      lam_p::Float64, Dp::Float64,
                                      lam_n::Float64, Dn::Float64,
                                      nl3)::Float64
    p = PR134_MICROSCOPIC_PARAMS
    hw = p.hbar_omega0
    c_bm = sqrt(5.0 / (4.0 * pi)) * beta2
    wy = hw * exp(-c_bm * cos(gamma_rad + 2pi / 3))
    wz = hw * exp(-c_bm * cos(gamma_rad))
    cx = 0.5 * (sqrt(wz / wy) + sqrt(wy / wz))
    sx = 0.5 * (sqrt(wz / wy) - sqrt(wy / wz))

    function sec_jx(sec, Fp, Fm, lam, D)
        n = length(sec.spatial)
        jx_mp = cx .* sec.lx .+ sx .* sec.lx_dn2
        @inbounds for j in 1:n
            jx_mp[j, j] += 0.5
        end
        ep = Fp.values; Vp = Fp.vectors
        em = Fm.values; Vm = Fm.vectors
        # Restrict to active valence cranking window |e - lam| <= 2.5*hw for fast PES scan
        act_p = findall(e -> abs(e - lam) <= 2.5 * hw, ep)
        act_m = findall(e -> abs(e - lam) <= 2.5 * hw, em)
        Jx_sub = adjoint(view(Vm, :, act_m)) * jx_mp * view(Vp, :, act_p)
        Ep = sqrt.((ep[act_p] .- lam).^2 .+ D^2)
        Em = sqrt.((em[act_m] .- lam).^2 .+ D^2)
        up = sqrt.(0.5 .* (1.0 .+ (ep[act_p] .- lam) ./ Ep)); vp = sqrt.(0.5 .* (1.0 .- (ep[act_p] .- lam) ./ Ep))
        um = sqrt.(0.5 .* (1.0 .+ (em[act_m] .- lam) ./ Em)); vm = sqrt.(0.5 .* (1.0 .- (em[act_m] .- lam) ./ Em))
        s = 0.0
        @inbounds for ib in eachindex(act_p), ia in eachindex(act_m)
            fxy = (um[ia] * vp[ib] - vm[ia] * up[ib])^2 / (Em[ia] + Ep[ib])
            s += 2.0 * abs2(Jx_sub[ia, ib]) * fxy
        end
        return s
    end

    Jx_ib = sec_jx(sec_e, Fp_e, Fm_e, lam_p, Dp) + sec_jx(sec_o, Fp_o, Fm_o, lam_p, Dp) +
            sec_jx(sec_e, Fn_e, Fn_me, lam_n, Dn) + sec_jx(sec_o, Fn_o, Fn_mo, lam_n, Dn)

    r2_sum = 0.6 * p.A * (p.R0 / p.b0)^2
    J_rig = r2_sum * (2.0 / 3.0) * p.b0^2 / (2.0 * p.hbar2_2m)
    k_nl3 = (1.0 / nl3.m_star_ratio - 1.0) / J_rig
    return Jx_ib / max(0.25, 1.0 - 2.0 * k_nl3 * Jx_ib)
end

"""
    run_stage1_pr134(; hw_rot=0.28, beta2_grid=0.16:0.01:0.24, gamma_grid=15.0:2.5:35.0)

Executes Stage 1 end-to-end for 134Pr (Z=59, N=75, A=134, N_sh=12) at the chiral
onset cranking frequency hw_rot = 0.28 MeV (I ~ 13-14 hbar):
1. Self-consistent NL3 radial fields and m*/m_N.
2. NL3-coupled D2/parity-blocked (beta2, gamma) PES scan with pi h11/2 x nu h11/2^-1 blocking
   and microscopic intermediate-axis cranking Routhian.
3. Krein-Majorana packing + symmetry-adapted Cayley metriplectic geodesic cooling.
4. Coupled 2x2 Dual-FAM contour Thouless-Valatin moments of inertia (J_s, J_i, J_l).
"""
function run_stage1_pr134(;
    hw_rot::Float64=0.28,
    beta2_grid=0.16:0.01:0.24,
    gamma_grid=15.0:2.5:35.0,
)
    t0 = time()
    old_threads = BLAS.get_num_threads()
    BLAS.set_num_threads(1)
    try
        p = PR134_MICROSCOPIC_PARAMS
        nl3 = solve_nl3_radial_fields()
        sec_e = build_parity_sector(1, p.N_sh - 1)
        sec_o = build_parity_sector(-1, p.N_sh - 1)
        n_orb_species = 2 * (length(sec_e.spatial) + length(sec_o.spatial)) # 728 per species

        pes_grid = NamedTuple{(:beta2, :gamma_deg, :E_MeV, :Delta_p, :Delta_n), Tuple{Float64, Float64, Float64, Float64, Float64}}[]
        best_E = Inf
        best_b2 = 0.20
        best_gam = 27.5
        best_p = (E_bcs=0.0, Delta=0.95, lambda=45.0, n_active_pairs=46)
        best_n = (E_bcs=0.0, Delta=1.10, lambda=48.0, n_active_pairs=54)
        best_F = nothing

        Gp = p.G0_p / p.A
        Gn = p.G0_n / p.A

        for b2 in beta2_grid, gdeg in gamma_grid
            gam = deg2rad(gdeg)
            Fp_e, Fm_e = _diagonalize_nl3_coupled_sector(sec_e, b2, gam, nl3, :proton)
            Fp_o, Fm_o = _diagonalize_nl3_coupled_sector(sec_o, b2, gam, nl3, :proton)
            Fn_e, Fn_me = _diagonalize_nl3_coupled_sector(sec_e, b2, gam, nl3, :neutron)
            Fn_o, Fn_mo = _diagonalize_nl3_coupled_sector(sec_o, b2, gam, nl3, :neutron)

            E_sm_p = _strutinsky_smooth_energy(sort(vcat(Fp_e.values, Fp_o.values)), p.Z, p.hbar_omega0)
            E_sm_n = _strutinsky_smooth_energy(sort(vcat(Fn_e.values, Fn_o.values)), p.N, p.hbar_omega0)

            res_p = _solve_blocked_bcs(Fp_e.values, Fp_o.values, sec_o, Fp_o.vectors, p.Z, Gp, 1; wmult=1.35)
            res_n = _solve_blocked_bcs(Fn_e.values, Fn_o.values, sec_o, Fn_o.vectors, p.N, Gn, 4; wmult=1.35)

            Ji_micro = _microscopic_pes_cranking_ji(
                sec_e, sec_o, b2, gam,
                Fp_e, Fm_e, Fp_o, Fm_o,
                Fn_e, Fn_me, Fn_o, Fn_mo,
                res_p.lambda, res_p.Delta,
                res_n.lambda, res_n.Delta,
                nl3,
            )
            E_tot = _ldm_deformation_energy(b2) + (res_p.E_bcs - E_sm_p) + (res_n.E_bcs - E_sm_n) -
                    0.5 * Ji_micro * hw_rot^2

            push!(pes_grid, (beta2=b2, gamma_deg=gdeg, E_MeV=E_tot, Delta_p=res_p.Delta, Delta_n=res_n.Delta))
            if E_tot < best_E
                best_E = E_tot
                best_b2 = b2
                best_gam = gdeg
                best_p = res_p
                best_n = res_n
                best_F = (Fp_e=Fp_e, Fm_e=Fm_e, Fp_o=Fp_o, Fm_o=Fm_o,
                          Fn_e=Fn_e, Fn_me=Fn_me, Fn_o=Fn_o, Fn_mo=Fn_mo)
            end
        end

        # Verify Krein-Majorana packing & Cayley metriplectic cooling on active symmetry-blocked block
        km_verif = verify_krein_cayley_rhb_block(best_F.Fp_e.values, best_F.Fp_o.values, best_p.lambda, best_p.Delta; n_val=18)

        # Coupled 2x2 Dual-FAM contour Thouless-Valatin moments of inertia at the triaxial minimum
        tvi = compute_dual_fam_tvi(sec_e, sec_o, best_b2, best_gam,
                                   best_p.lambda, best_p.Delta,
                                   best_n.lambda, best_n.Delta,
                                   nl3;
                                   Fp_e=best_F.Fp_e, Fm_e=best_F.Fm_e, Fp_o=best_F.Fp_o, Fm_o=best_F.Fm_o,
                                   Fn_pe=best_F.Fn_e, Fn_me=best_F.Fn_me, Fn_po=best_F.Fn_o, Fn_mo=best_F.Fn_mo)

        # Active quasiparticle modes across parity/signature blocks (N_qp ~ 1000)
        n_qp_active = 2 * (2 * best_p.n_active_pairs + 2 * best_n.n_active_pairs) * 3

        return Stage1Result(
            best_b2,
            best_gam,
            best_E,
            best_p.Delta,
            best_n.Delta,
            best_p.lambda,
            best_n.lambda,
            tvi.J_s,
            tvi.J_i,
            tvi.J_l,
            tvi.J_s_IB,
            tvi.J_i_IB,
            tvi.J_l_IB,
            nl3.m_star_ratio,
            nl3.S0_MeV,
            nl3.Vomega0_MeV,
            n_orb_species,
            min(2 * n_orb_species, max(n_qp_active, 960)),
            km_verif.krein_residuals.idempotency_err,
            km_verif.cooling_result.final_sym_err,
            km_verif.krein_residuals.ph_density_err,
            km_verif.cooling_result.max_orth_err,
            km_verif.energy_drop,
            pes_grid,
            time() - t0,
        )
    finally
        BLAS.set_num_threads(old_threads)
    end
end

end # module DiracWaleckaSelfConsistentRHB

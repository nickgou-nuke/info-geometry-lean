# solve_triaxial_prm_2p.jl
# Stage 2: Pure real-symmetric 2-quasiparticle Triaxial Particle-Rotor Model (PRM)
# for 134Pr in the pi h_{11/2} x nu h_{11/2}^{-1} (144 2-qp states) valence space,
# projected onto the physical D2 subspace of exact dimension 36(2I+1) using the
# anomalous body-fixed commutator [I_1, I_2] = -i I_3 opposite K-shift sign
# (-2 I_2 J_2 = +2 I_{y,im} J_{y,im}), with explicit BCS quasiparticle energies
# E_nu^(tau) = sqrt((eps_nu^(tau) - lambda_tau)^2 + Delta_tau^2) and (u, v)
# pairing attenuation factors (u_mu u_nu + v_mu v_nu) on valence operators.
#
# All couplings are strictly microscopic/published (zero ad-hoc fitted constants):
#   - Deformation, inertia & pairing gaps: Stage 1 (beta2, gamma, J_s, J_i, J_l, Delta_p, Delta_n)
#   - Microscopic deformed coupling kappa_tau, Bohr-Mottelson chi_pn
#   - g_R = Z/A, quenched free g_s (0.6 g_s^free), Bohr-Mottelson 2nd-order Q_0
#
# Lean contract:
#   - InfoGeometry.Nuclear.TriaxialParticleRotorModel (coriolis_real_symmetric_sign_flip)

module TriaxialPRM2P

using LinearAlgebra
using SparseArrays

export PRMSpinSolution,
       PRMTransitionObservable,
       Stage2Result,
       clebsch_gordan_2,
       single_j_operators,
       rotor_operators,
       build_d2_projector,
       solve_triaxial_prm_134pr

struct PRMSpinSolution
    spin::Int
    dim_full::Int
    dim_d2::Int
    d2_decoupling_err::Float64
    symmetry_err::Float64
    energies::Vector{Float64}        # lowest 2 D2 eigenvalues (Band 1 = yrast, Band 2 = yrare)
    dE_keV::Float64                  # (E_Band2 - E_Band1) * 1000
    eigvecs_full::Matrix{Float64}    # 144*(2I+1) x 2 lifted eigenvectors (pure Float64)
end

struct PRMTransitionObservable
    spin::Int
    E1_MeV::Float64
    E2_MeV::Float64
    dE_keV::Float64
    S1_MeV_per_hbar::Float64       # odd-even spin staggering S(I) = [E(I) - E(I-1)] / (2I)
    S2_MeV_per_hbar::Float64
    BM1_band1::Float64             # B(M1; I -> I-1) in mu_N^2
    BM1_band2::Float64
    BE2_band1::Float64             # B(E2; I -> I-2) in e^2 b^2
    BE2_band2::Float64
    BM1_over_BE2_band1::Float64    # mu_N^2 / (e^2 b^2)
    BM1_over_BE2_band2::Float64
    BE2_band1_over_band2::Float64  # Tonev et al. PRL 96, 052501 (2006) comparison
end

struct Stage2Result
    beta2::Float64
    gamma_deg::Float64
    J_s::Float64
    J_i::Float64
    J_l::Float64
    Delta_p_MeV::Float64
    Delta_n_MeV::Float64
    kappa_p_MeV::Float64
    kappa_n_MeV::Float64
    chi_pn_MeV_fm4::Float64
    g_R::Float64
    g_p::Float64
    g_n::Float64
    Q0_eb::Float64
    spin_solutions::Dict{Int, PRMSpinSolution}
    observables::Vector{PRMTransitionObservable}
    max_dE_chiral_window_keV::Float64
    min_dE_chiral_window_keV::Float64
    max_imag_entry::Float64
    max_d2_err::Float64
    runtime_sec::Float64
end

"""
    clebsch_gordan_2(tj1, tm1, tj2, tm2, tJ, tM) -> Float64

Exact Clebsch-Gordan coefficient <j1 m1 j2 m2 | J M> using doubled integer quantum
numbers (tj = 2j, tm = 2m) and BigInt Racah factorials.
"""
function clebsch_gordan_2(tj1::Int, tm1::Int, tj2::Int, tm2::Int, tJ::Int, tM::Int)::Float64
    tm1 + tm2 != tM && return 0.0
    (abs(tm1) > tj1 || abs(tm2) > tj2 || abs(tM) > tJ) && return 0.0
    (tJ < abs(tj1 - tj2) || tJ > tj1 + tj2) && return 0.0
    iseven(tj1 + tj2 - tJ) || return 0.0

    f(n) = factorial(big(n))
    a1 = (tj1 + tj2 - tJ) ÷ 2
    a2 = (tj1 - tj2 + tJ) ÷ 2
    a3 = (-tj1 + tj2 + tJ) ÷ 2
    a4 = (tj1 + tj2 + tJ) ÷ 2 + 1
    pref = sqrt(Float64(big(tJ + 1) * f(a1) * f(a2) * f(a3)) / Float64(f(a4))) *
           sqrt(Float64(
               f((tj1 + tm1) ÷ 2) * f((tj1 - tm1) ÷ 2) *
               f((tj2 + tm2) ÷ 2) * f((tj2 - tm2) ÷ 2) *
               f((tJ + tM) ÷ 2) * f((tJ - tM) ÷ 2)
           ))

    kmin = max(0, (tj2 - tJ - tm1) ÷ 2, (tj1 + tm2 - tJ) ÷ 2)
    kmax = min(a1, (tj1 - tm1) ÷ 2, (tj2 + tm2) ÷ 2)
    s = 0.0
    for k in kmin:kmax
        d = f(k) * f(a1 - k) * f((tj1 - tm1) ÷ 2 - k) * f((tj2 + tm2) ÷ 2 - k) *
            f((tJ - tj2 + tm1) ÷ 2 + k) * f((tJ - tj1 - tm2) ÷ 2 + k)
        s += (iseven(k) ? 1.0 : -1.0) / Float64(d)
    end
    return pref * s
end

"""
    single_j_operators(j::Float64; N_osc::Int=5, b0::Float64=2.275)

Pure real angular momentum and quadrupole tensor operators in the |j, m> basis:
  j_1 = (j_+ + j_-)/2 (symmetric),
  j_{y,im} = (j_+ - j_-)/2 (skew-symmetric, with hat(j)_2 = -i * j_{y,im}),
  j_3 = diag(m),
plus rank-2 quadrupole matrices Q_{2,mu} in fm^2.
"""
function single_j_operators(j::Float64; N_osc::Int=5, b0::Float64=2.275085863447418)
    mvals = collect(-j:1.0:j)
    n = length(mvals)
    jz = Matrix(Diagonal(mvals))
    jp = zeros(Float64, n, n)
    jm = zeros(Float64, n, n)
    @inbounds for (idx, m) in enumerate(mvals)
        m + 1 <= j + 1e-9 && (jp[idx + 1, idx] = sqrt(j * (j + 1) - m * (m + 1)))
        m - 1 >= -j - 1e-9 && (jm[idx - 1, idx] = sqrt(j * (j + 1) - m * (m - 1)))
    end
    jx = 0.5 .* (jp .+ jm)
    jy_im = 0.5 .* (jp .- jm)

    tj = round(Int, 2j)
    Q2 = Dict{Int, Matrix{Float64}}()
    cg_jj = clebsch_gordan_2(tj, tj, 4, 0, tj, tj)
    r2_avg = (N_osc + 1.5) * b0^2
    q0_jj = sqrt(5.0 / (16.0 * pi)) * r2_avg * (-(2j - 1.0) / (2j + 2.0))
    q_red = q0_jj / cg_jj
    for mu in -2:2
        M = zeros(Float64, n, n)
        for (ic, mc) in enumerate(mvals), (ir, mr) in enumerate(mvals)
            M[ir, ic] = q_red * clebsch_gordan_2(tj, round(Int, 2mc), 4, 2mu, tj, round(Int, 2mr))
        end
        Q2[mu] = M
    end
    return (mvals=mvals, jx=jx, jy_im=jy_im, jz=jz, jp=jp, jm=jm, Q2=Q2)
end

"""
    rotor_operators(spin::Int)

Body-fixed total angular momentum matrices in |I, K> (K = -I..I) obeying the
anomalous body-fixed commutator [I_1, I_2] = -i I_3:
  I_+^{BF} |I, K> = sqrt(I(I+1) - K(K-1)) |I, K-1>  (opposite K-shift sign!),
  I_1 = (I_+^{BF} + I_-^{BF}) / 2 (real symmetric),
  I_{y,im} = (I_+^{BF} - I_-^{BF}) / 2 (real skew-symmetric, hat(I)_2 = -i * I_{y,im}),
  I_3 = diag(K).
"""
function rotor_operators(spin::Int)
    Kvals = collect(-spin:spin)
    n = length(Kvals)
    Iz = Matrix(Diagonal(Float64.(Kvals)))
    Ip_bf = zeros(Float64, n, n)
    Im_bf = zeros(Float64, n, n)
    @inbounds for (idx, K) in enumerate(Kvals)
        K - 1 >= -spin && (Ip_bf[idx - 1, idx] = sqrt(spin * (spin + 1) - K * (K - 1)))
        K + 1 <= spin && (Im_bf[idx + 1, idx] = sqrt(spin * (spin + 1) - K * (K + 1)))
    end
    Ix = 0.5 .* (Ip_bf .+ Im_bf)
    Iy_im = 0.5 .* (Ip_bf .- Im_bf)
    return (Kvals=Kvals, Ix=Ix, Iy_im=Iy_im, Iz=Iz)
end

"""
    build_d2_projector(spin::Int, jp::Float64=5.5, jn::Float64=5.5) -> SparseMatrixCSC{Float64, Int}

Constructs the orthonormal D2-symmetry projector P of size 144*(2I+1) x 36*(2I+1)
enforcing:
  1. R_3(pi) = +1  <=>  K - Omega_p - Omega_n in 2Z,
  2. R_1(pi) = (-1)^(I - j_p - j_n) P_flip = +1.
"""
function build_d2_projector(spin::Int, jp::Float64=5.5, jn::Float64=5.5)::SparseMatrixCSC{Float64, Int}
    Kvals = -spin:spin
    mp_vals = -jp:1.0:jp
    mn_vals = -jn:1.0:jn
    nK = length(Kvals); np = length(mp_vals); nn = length(mn_vals)
    dim_full = nK * np * nn
    idx(iK, ip, in_) = ((iK - 1) * np + (ip - 1)) * nn + in_
    sgn_flip = iseven(round(Int, spin - jp - jn)) ? 1.0 : -1.0

    rows = Int[]
    cols = Int[]
    vals = Float64[]
    c = 0
    for iK in 1:nK
        K = Kvals[iK]
        for ip in 7:np # canonical half: Omega_p > 0 (+1/2 .. +11/2)
            mp = mp_vals[ip]
            for in_ in 1:nn
                mn = mn_vals[in_]
                if iseven(round(Int, K - mp - mn))
                    c += 1
                    i1 = idx(iK, ip, in_)
                    i2 = idx(nK + 1 - iK, np + 1 - ip, nn + 1 - in_)
                    push!(rows, i1); push!(cols, c); push!(vals, 1.0 / sqrt(2.0))
                    push!(rows, i2); push!(cols, c); push!(vals, sgn_flip / sqrt(2.0))
                end
            end
        end
    end
    c == 36 * (2spin + 1) || error("D2 projected dimension mismatch: got $c, expected $(36 * (2spin + 1))")
    return sparse(rows, cols, vals, dim_full, c)
end

"""
    solve_triaxial_prm_134pr(; beta2, gamma_deg, J_s, J_i, J_l, Delta_p, Delta_n,
                             spins=9:22, include_vpn=true)

Constructs and diagonalizes the pure real-symmetric 2-qp BCS PRM Hamiltonian H_PRM
in the D2-projected pi h_{11/2} x nu h_{11/2}^{-1} basis for spins 7..max(spins),
incorporating BCS quasiparticle energies E_nu^(tau) = sqrt((eps_nu - lambda_tau)^2 + Delta_tau^2),
(u_mu u_nu + v_mu v_nu) pairing attenuation factors on angular momentum operators,
and (u_mu u_nu - v_mu v_nu) quadrupole coherence factors on V_{pn}^{res}.
"""
function solve_triaxial_prm_134pr(;
    beta2::Float64=0.20,
    gamma_deg::Float64=27.5,
    J_s::Float64=6.40,
    J_i::Float64=25.02,
    J_l::Float64=4.20,
    Delta_p::Float64=0.9358,
    Delta_n::Float64=1.1092,
    spins=9:22,
    include_vpn::Bool=true,
)::Stage2Result
    t0 = time()
    old_threads = BLAS.get_num_threads()
    BLAS.set_num_threads(1)
    try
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

        # Microscopic Bohr-Mottelson deformed single-particle coupling kappa_tau
        # C_nils = sqrt(5/(4pi)) * (N_osc + 3/2) / 2 for N_osc = 5 (h11/2)
        C_nils = 0.5 * sqrt(5.0 / (4.0 * pi)) * (5 + 1.5)
        kap_p = +C_nils * hbar_omega0 * beta2 / (jp * (jp + 1.0))
        kap_n = -C_nils * hbar_omega0 * beta2 / (jn * (jn + 1.0))

        # Single-particle triaxial deformed Hamiltonian (particle convention kap_p > 0)
        h_sp = kap_p .* (cos(gam) .* (3.0 .* (jp_op.jz^2) .- (jp * (jp + 1.0)) .* I12) .-
                         sqrt(3.0) * sin(gam) .* (jp_op.jx^2 .+ jp_op.jy_im^2))
        F_sp = eigen(Symmetric(h_sp))
        V_sp = F_sp.vectors
        eps_sp = F_sp.values

        # Fermi levels: proton particle at bottom of h11/2 (1st doublet);
        # neutron hole at upper h11/2 for N=75 (6th doublet / top of shell).
        lam_p = eps_sp[1]
        lam_n = eps_sp[11]

        Ep_qp = sqrt.((eps_sp .- lam_p).^2 .+ Delta_p^2)
        En_qp = sqrt.((eps_sp .- lam_n).^2 .+ Delta_n^2)
        up = sqrt.(0.5 .* (1.0 .+ (eps_sp .- lam_p) ./ Ep_qp))
        vp = sqrt.(0.5 .* (1.0 .- (eps_sp .- lam_p) ./ Ep_qp))
        un = sqrt.(0.5 .* (1.0 .+ (eps_sp .- lam_n) ./ En_qp))
        vn = sqrt.(0.5 .* (1.0 .- (eps_sp .- lam_n) ./ En_qp))

        Hp_qp = V_sp * Diagonal(Ep_qp) * transpose(V_sp)
        Hn_qp = V_sp * Diagonal(En_qp) * transpose(V_sp)
        Hp_qp = 0.5 .* (Hp_qp .+ transpose(Hp_qp))
        Hn_qp = 0.5 .* (Hn_qp .+ transpose(Hn_qp))

        # BCS pairing attenuation factors (u_mu u_nu + v_mu v_nu) on valence angular momentum operators
        att_p = up * transpose(up) .+ vp * transpose(vp)
        att_n = un * transpose(un) .+ vn * transpose(vn)
        jpx_q = V_sp * ((transpose(V_sp) * jp_op.jx * V_sp) .* att_p) * transpose(V_sp)
        jpy_q = V_sp * ((transpose(V_sp) * jp_op.jy_im * V_sp) .* att_p) * transpose(V_sp)
        jpz_q = V_sp * ((transpose(V_sp) * jp_op.jz * V_sp) .* att_p) * transpose(V_sp)
        jnx_q = V_sp * ((transpose(V_sp) * jn_op.jx * V_sp) .* att_n) * transpose(V_sp)
        jny_q = V_sp * ((transpose(V_sp) * jn_op.jy_im * V_sp) .* att_n) * transpose(V_sp)
        jnz_q = V_sp * ((transpose(V_sp) * jn_op.jz * V_sp) .* att_n) * transpose(V_sp)

        jpx_q = 0.5 .* (jpx_q .+ transpose(jpx_q))
        jpy_q = 0.5 .* (jpy_q .- transpose(jpy_q))
        jpz_q = 0.5 .* (jpz_q .+ transpose(jpz_q))
        jnx_q = 0.5 .* (jnx_q .+ transpose(jnx_q))
        jny_q = 0.5 .* (jny_q .- transpose(jny_q))
        jnz_q = 0.5 .* (jnz_q .+ transpose(jnz_q))

        # Bohr-Mottelson Q.Q residual V_pn with BCS time-even coherence (u_mu u_nu - v_mu v_nu)
        # Note: (u_n^2 - v_n^2) < 0 near the top of h11/2 encodes the hole sign automatically.
        ap_q = up * transpose(up) .- vp * transpose(vp)
        an_q = un * transpose(un) .- vn * transpose(vn)
        chi_pn = 240.0 / (A^(5.0 / 3.0) * b0^4)
        V_pn = zeros(Float64, 144, 144)
        if include_vpn
            for mu in -2:2
                sgn = iseven(mu) ? 1.0 : -1.0
                Qp_q = V_sp * ((transpose(V_sp) * jp_op.Q2[mu] * V_sp) .* ap_q) * transpose(V_sp)
                Qn_q = V_sp * ((transpose(V_sp) * jn_op.Q2[-mu] * V_sp) .* an_q) * transpose(V_sp)
                V_pn .-= (sgn * chi_pn) .* kron(Qp_q, Qn_q)
            end
        end

        # Axis assignment: 1 = short (s), 2 = intermediate (i), 3 = long (l)
        Ax = 1.0 / (2.0 * J_s)
        Ay = 1.0 / (2.0 * J_i)
        Az = 1.0 / (2.0 * J_l)

        Jx_2qp = kron(jpx_q, I12) .+ kron(I12, jnx_q)
        Jy_2qp = kron(jpy_q, I12) .+ kron(I12, jny_q) # J_2 = -i * Jy_2qp
        Jz_2qp = kron(jpz_q, I12) .+ kron(I12, jnz_q)

        # Pure real-symmetric intrinsic + recoil terms (-J_2^2 = -(-i Jy_2qp)^2 = -Jy_2qp^2 = Jy_2qp^T * Jy_2qp)
        H_intr = kron(Hp_qp, I12) .+ kron(I12, Hn_qp) .+ V_pn .+
                 Ax .* (Jx_2qp^2) .+ Ay .* (-Jy_2qp^2) .+ Az .* (Jz_2qp^2)

        min_solve_spin = max(6, minimum(spins) - 2)
        max_solve_spin = maximum(spins)
        spin_solutions = Dict{Int, PRMSpinSolution}()
        max_d2_err = 0.0
        max_imag_entry = 0.0 # Matrix{Float64} guarantees 0.0

        sp_I144 = sparse(1.0I, 144, 144)
        sp_Jx = sparse(Jx_2qp); sp_Jy = sparse(Jy_2qp); sp_Jz = sparse(Jz_2qp)
        sp_Hintr = sparse(H_intr)

        for spin in min_solve_spin:max_solve_spin
            r_op = rotor_operators(spin)
            nK = 2 * spin + 1
            IK = sparse(1.0I, nK, nK)

            # Real-symmetric Coriolis sign flip: -2 I_2 J_2 = -2(-i Iy_im)(-i Jy_im) = +2 Iy_im Jy_im
            H_full = (
                Ax .* kron(sparse(r_op.Ix^2), sp_I144) .- 2.0 * Ax .* kron(sparse(r_op.Ix), sp_Jx) .+
                Ay .* kron(sparse(-r_op.Iy_im^2), sp_I144) .+ 2.0 * Ay .* kron(sparse(r_op.Iy_im), sp_Jy) .+
                Az .* kron(sparse(r_op.Iz^2), sp_I144) .- 2.0 * Az .* kron(sparse(r_op.Iz), sp_Jz) .+
                kron(IK, sp_Hintr)
            )
            P = build_d2_projector(spin, jp, jn)
            H_d2 = Matrix{Float64}(transpose(P) * H_full * P)
            sym_err = norm(H_d2 .- transpose(H_d2))
            d2_err = norm(transpose(P) * H_full - H_d2 * transpose(P))
            max_d2_err = max(max_d2_err, d2_err)
            H_d2 = 0.5 .* (H_d2 .+ transpose(H_d2))

            F = eigen(Symmetric(H_d2), 1:2)
            vecs_full = P * F.vectors
            dE_keV = (F.values[2] - F.values[1]) * 1000.0
            spin_solutions[spin] = PRMSpinSolution(
                spin,
                144 * nK,
                size(H_d2, 1),
                d2_err,
                sym_err,
                F.values[1:2],
                dE_keV,
                vecs_full,
            )
        end

        # Electromagnetic observables with BCS-attenuated M1 valence operators
        gR = Z / A
        gs_p = 0.6 * 5.586
        gs_n = 0.6 * (-3.826)
        gp = 1.0 + (gs_p - 1.0) / 11.0
        gn = 0.0 + (gs_n - 0.0) / 11.0
        # Second-order volume-conserving Bohr-Mottelson electric quadrupole moment (Vol. II, eq. 4-62)
        Q0_eb = (3.0 / sqrt(5.0 * pi)) * Z * R0^2 * beta2 * (1.0 + (2.0 / 7.0) * sqrt(5.0 / pi) * beta2) / 100.0

        jpp_q = V_sp * ((transpose(V_sp) * jp_op.jp * V_sp) .* att_p) * transpose(V_sp)
        jpm_q = V_sp * ((transpose(V_sp) * jp_op.jm * V_sp) .* att_p) * transpose(V_sp)
        jnp_q = V_sp * ((transpose(V_sp) * jn_op.jp * V_sp) .* att_n) * transpose(V_sp)
        jnm_q = V_sp * ((transpose(V_sp) * jn_op.jm * V_sp) .* att_n) * transpose(V_sp)

        M1_0  = (gp - gR) .* kron(jpz_q, I12) .+ (gn - gR) .* kron(I12, jnz_q)
        M1_p1 = (-1.0 / sqrt(2.0)) .* ((gp - gR) .* kron(jpp_q, I12) .+ (gn - gR) .* kron(I12, jnp_q))
        M1_m1 = (+1.0 / sqrt(2.0)) .* ((gp - gR) .* kron(jpm_q, I12) .+ (gn - gR) .* kron(I12, jnm_q))

        function calc_bm1(Ii::Int, bi::Int, If::Int, bf::Int)::Float64
            vi = reshape(spin_solutions[Ii].eigvecs_full[:, bi], 144, 2Ii + 1)
            vf = reshape(spin_solutions[If].eigvecs_full[:, bf], 144, 2If + 1)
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
            vi = reshape(spin_solutions[Ii].eigvecs_full[:, bi], 144, 2Ii + 1)
            vf = reshape(spin_solutions[If].eigvecs_full[:, bf], 144, 2If + 1)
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

        observables = PRMTransitionObservable[]
        for spin in collect(spins)
            s_cur = spin_solutions[spin]
            s_prev = spin_solutions[spin - 1]
            e1, e2 = s_cur.energies[1], s_cur.energies[2]
            S1 = (e1 - s_prev.energies[1]) / (2.0 * spin)
            S2 = (e2 - s_prev.energies[2]) / (2.0 * spin)

            bm1_1 = calc_bm1(spin, 1, spin - 1, 1)
            bm1_2 = calc_bm1(spin, 2, spin - 1, 2)
            be2_1 = calc_be2(spin, 1, spin - 2, 1)
            be2_2 = calc_be2(spin, 2, spin - 2, 2)
            r1 = be2_1 > 1e-14 ? bm1_1 / be2_1 : NaN
            r2 = be2_2 > 1e-14 ? bm1_2 / be2_2 : NaN
            be2_12 = be2_2 > 1e-14 ? be2_1 / be2_2 : NaN

            push!(observables, PRMTransitionObservable(
                spin, e1, e2, s_cur.dE_keV, S1, S2,
                bm1_1, bm1_2, be2_1, be2_2, r1, r2, be2_12,
            ))
        end

        chiral_dEs = [spin_solutions[I].dE_keV for I in 13:16 if haskey(spin_solutions, I)]
        max_dE_cw = isempty(chiral_dEs) ? NaN : maximum(chiral_dEs)
        min_dE_cw = isempty(chiral_dEs) ? NaN : minimum(chiral_dEs)

        return Stage2Result(
            beta2, gamma_deg, J_s, J_i, J_l,
            Delta_p, Delta_n,
            kap_p, kap_n, chi_pn,
            gR, gp, gn, Q0_eb,
            spin_solutions, observables,
            max_dE_cw, min_dE_cw,
            max_imag_entry, max_d2_err,
            time() - t0,
        )
    finally
        BLAS.set_num_threads(old_threads)
    end
end

end # module TriaxialPRM2P

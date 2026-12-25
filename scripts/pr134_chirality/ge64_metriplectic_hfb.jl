# ge64_metriplectic_hfb.jl
# Symmetry-adapted Cayley-retracted metriplectic geodesic cooling on O(2N)/U(N)
# in the 4N x 4N real Krein-Majorana representation.
#
# Lean contract:
#   - InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic
#     (cayleyGenerator_skew, cayley_update_preserves_symmetry, double_commutator_entropy_nonneg)
#   - InfoGeometry.Physics.FiniteMetriplecticDynamics

module Ge64MetriplecticHFB

using LinearAlgebra
include("krein_real_tensor_bridge.jl")
include("ge64_hfb_grassmann.jl")
using .KreinRealTensorBridge
using .Ge64HFBGrassmann

export metriplectic_skew_generator, metriplectic_cayley_step,
       initialize_krein_hfb_density, cool_hfb_density

"""
    metriplectic_skew_generator(R_km, H_km, gradS, J_R; eta_H=0.0, eta_S=0.25) -> Matrix{Float64}

Constructs the exact skew-symmetric Cayley retraction generator:
  Omega = eta_H * (J_R * H_km) + eta_S * (R_km * gradS - gradS * R_km).
Note that J_R * H_km is skew-symmetric when [J_R, H_km] = 0 and H_km^T = H_km,
and [R_km, gradS] is skew-symmetric when R_km^T = R_km and gradS^T = gradS.
"""
function metriplectic_skew_generator(R_km::AbstractMatrix{<:Real},
                                     H_km::AbstractMatrix{<:Real},
                                     gradS::AbstractMatrix{<:Real},
                                     J_R::AbstractMatrix{<:Real};
                                     eta_H::Real=0.0,
                                     eta_S::Real=0.25)::Matrix{Float64}
    ham_part = Float64(eta_H) .* (J_R * H_km)
    diss_part = Float64(eta_S) .* (R_km * gradS .- gradS * R_km)
    Omega = ham_part .+ diss_part
    return 0.5 .* (Omega .- transpose(Omega))
end

"""
    metriplectic_cayley_step(R_km, H_km, gradS, J_R; eta_H=0.0, eta_S=0.25)

Performs one exact Cayley-retracted metriplectic update:
  R_next = (I - Omega)(I + Omega)^{-1} R_km (I + Omega)(I - Omega)^{-1}.
Returns (R_next, U, Omega, dS_diss) where dS_diss = ||[R_km, gradS]||_F^2 >= 0
is the exact double-commutator entropy production rate tr(gradS * [R_km, [R_km, gradS]]).
"""
function metriplectic_cayley_step(R_km::AbstractMatrix{<:Real},
                                  H_km::AbstractMatrix{<:Real},
                                  gradS::AbstractMatrix{<:Real},
                                  J_R::AbstractMatrix{<:Real};
                                  eta_H::Real=0.0,
                                  eta_S::Real=0.25)
    Omega = metriplectic_skew_generator(R_km, H_km, gradS, J_R; eta_H=eta_H, eta_S=eta_S)
    U = cayley_orthogonal(Omega)
    R_next = U * Float64.(R_km) * transpose(U)
    R_next = 0.5 .* (R_next .+ transpose(R_next))
    comm_RS = R_km * gradS .- gradS * R_km
    # Tr(gradS * [R, [R, gradS]]) = ||[R, gradS]||_F^2 >= 0
    dS_diss = sum(abs2, comm_RS)
    return (R_next = R_next, U = U, Omega = Omega, dS_diss = dS_diss)
end

"""
    initialize_krein_hfb_density(H_km, J_R, sym_ops; perturb_scale=0.15)

Builds an exact symmetric, idempotent, particle-hole-dual Krein-Majorana density R0
commuting with J_R and all symmetries in `sym_ops`, optionally perturbed away from
eigenstates of H_km via a symmetry-adapted Cayley rotation so cooling can be observed.
"""
function initialize_krein_hfb_density(H_km::AbstractMatrix{<:Real},
                                      J_R::AbstractMatrix{<:Real};
                                      sym_ops::Vector{Matrix{Float64}}=Matrix{Float64}[],
                                      perturb_scale::Real=0.15)::Matrix{Float64}
    fourN = size(H_km, 1)
    mod(fourN, 4) == 0 || throw(DimensionMismatch("H_km must be 4N x 4N"))
    N = fourN ÷ 4
    # Unpack complex 2N x 2N HFB Hamiltonian so R0 respects exact Krein & PH structure
    H_C = krein_unpack(H_km)
    H_C = 0.5 .* (H_C .+ adjoint(H_C))
    F = eigen(Hermitian(H_C))
    # Occupy the N negative-energy quasiparticle states (exact PH-symmetric projector)
    occ = F.values .< 0.0
    if count(occ) != N
        # Enforce half-filling N out of 2N if near zero eigenvalue
        perm = sortperm(F.values)
        occ = falses(2N)
        occ[perm[1:N]] .= true
    end
    V_occ = F.vectors[:, occ]
    R0_C = V_occ * adjoint(V_occ)
    R0_km = krein_pack(R0_C)
    R0_km = 0.5 .* (R0_km .+ transpose(R0_km))

    if perturb_scale > 0
        # Construct a deterministic symmetry-preserving skew perturbation that commutes with
        # J_R, C_R, and all sym_ops by averaging an off-diagonal antisymmetric seed.
        C_R = krein_ph_involution_real(N)
        # Seed from a shifted symmetric operator S_seed that commutes with C_R -> [R0, S_seed] commutes with C_R?
        # Wait: C_R H C_R = -H, so any odd-under-C_R symmetric matrix gives [R0, S_seed] commuting with C_R!
        # Seed from a Hermitian PH-symmetric perturbation (skew-symmetric Delta_seed)
        Delta_seed = zeros(ComplexF64, N, N)
        for k in 1:2:(N - 1)
            Delta_seed[k, k + 1] = 0.25 + 0.0im
            Delta_seed[k + 1, k] = -0.25 + 0.0im
        end
        H_shift = krein_pack(hfb_hamiltonian_complex(
            Diagonal(collect(1.0:N) ./ N),
            Delta_seed,
            0.0,
        ))
        # Project H_shift onto the commutant of sym_ops (for unitary involutions Pi^2 = I)
        for Pi in sym_ops
            H_shift = 0.5 .* (H_shift .+ Pi * H_shift * transpose(Pi))
        end
        H_shift = 0.5 .* (H_shift .+ transpose(H_shift))
        Om0 = Float64(perturb_scale) .* (R0_km * H_shift .- H_shift * R0_km)
        Om0 = 0.5 .* (Om0 .- transpose(Om0))
        U0 = cayley_orthogonal(Om0)
        R0_km = U0 * R0_km * transpose(U0)
        R0_km = 0.5 .* (R0_km .+ transpose(R0_km))
    end
    return R0_km
end

"""
    cool_hfb_density(R0_km, H_builder, J_R; n_steps=80, eta_H=0.02, eta_S=0.35,
                     sym_ops=Matrix{Float64}[], tol=1e-10)

Runs symmetry-adapted Cayley-retracted metriplectic geodesic cooling on the Krein-Majorana
Grassmannian O(2N)/U(N) with gradS = -H_km (monotonic HFB energy cooling).
`H_builder(R_km)` returns the symmetric Krein-Majorana Hamiltonian `H_km` at density `R_km`.
"""
function cool_hfb_density(R0_km::AbstractMatrix{<:Real},
                          H_builder::Function,
                          J_R::AbstractMatrix{<:Real};
                          n_steps::Int=80,
                          eta_H::Real=0.02,
                          eta_S::Real=0.35,
                          sym_ops::Vector{Matrix{Float64}}=Matrix{Float64}[],
                          tol::Real=1e-10)
    R = 0.5 .* (Float64.(R0_km) .+ transpose(Float64.(R0_km)))
    fourN = size(R, 1)
    I4N = Matrix{Float64}(I, fourN, fourN)

    energies = Float64[]
    comm_residuals = Float64[]
    sym_residuals = Float64[]
    idem_residuals = Float64[]
    orth_residuals = Float64[]
    dS_values = Float64[]

    E_cur = 0.25 * tr(H_builder(R) * R)
    push!(energies, E_cur)

    for step in 1:n_steps
        H = H_builder(R)
        H = 0.5 .* (H .+ transpose(H))
        comm_norm = norm(R * H .- H * R)
        push!(comm_residuals, comm_norm)
        push!(idem_residuals, norm(R * R .- R))
        sym_err = isempty(sym_ops) ? 0.0 : maximum(norm(Pi * R .- R * Pi) for Pi in sym_ops)
        push!(sym_residuals, sym_err)

        comm_norm <= tol && break

        # Spectral scaling (L1 operator norm upper-bounds spectral radius for symmetric matrices without SVD)
        spec_scale = 1.0 / max(1.0, opnorm(H, 1))
        eta_s_try = Float64(eta_S) * spec_scale
        eta_h_try = Float64(eta_H) * spec_scale
        gradS = -H

        accepted = false
        R_cand = R
        U_cand = I4N
        dS_cand = 0.0
        E_cand = E_cur

        for ls in 1:10
            res = metriplectic_cayley_step(R, H, gradS, J_R; eta_H=eta_h_try, eta_S=eta_s_try)
            H_cand = H_builder(res.R_next)
            E_try = 0.25 * tr(H_cand * res.R_next)
            if E_try <= E_cur + 1e-13 * abs(E_cur)
                R_cand = res.R_next
                U_cand = res.U
                dS_cand = res.dS_diss
                E_cand = E_try
                accepted = true
                break
            end
            eta_s_try *= 0.5
            eta_h_try *= 0.5
        end

        if accepted
            R = R_cand
            E_cur = E_cand
            push!(energies, E_cur)
            push!(orth_residuals, norm(transpose(U_cand) * U_cand .- I4N))
            push!(dS_values, dS_cand)
        else
            push!(orth_residuals, 0.0)
            push!(dS_values, 0.0)
            break
        end
    end

    H_fin = H_builder(R)
    final_comm = norm(R * H_fin .- H_fin * R)
    final_idem = norm(R * R .- R)
    final_sym = isempty(sym_ops) ? 0.0 : maximum(norm(Pi * R .- R * Pi) for Pi in sym_ops)

    return (
        R_km = R,
        H_km = H_fin,
        energies = energies,
        comm_residuals = comm_residuals,
        sym_residuals = sym_residuals,
        idem_residuals = idem_residuals,
        orth_residuals = orth_residuals,
        dS_values = dS_values,
        final_comm_err = final_comm,
        final_idem_err = final_idem,
        final_sym_err = final_sym,
        max_orth_err = isempty(orth_residuals) ? 0.0 : maximum(orth_residuals),
    )
end

end # module Ge64MetriplecticHFB

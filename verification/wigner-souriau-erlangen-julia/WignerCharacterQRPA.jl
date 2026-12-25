# Clean-room implementation of Wigner Little Group (1939) characters,
# Souriau Massieu-Planck thermodynamics, Inonu-Wigner SO(3) -> E(2)
# contraction with Schur-Sylvester Drazin splitting, and Pauli-Lubanski
# Casimir invariants. Uses Julia 1.10.5 standard library only.

module WignerCharacterQRPA

using LinearAlgebra

export wigner_character_so3,
       wigner_souriau_partition_function,
       inonu_wigner_e2_contraction,
       extract_pauli_lubanski_casimirs

"""
Validate that `J` is a finite non-negative integer or half-integer spin,
returning `2J` as an `Int`.
"""
function _validate_spin(J::Real)::Int
    isfinite(J) || throw(ArgumentError("Spin J must be finite, got $J"))
    J >= 0 || throw(ArgumentError("Spin J must be non-negative, got $J"))
    twoJ_float = 2 * Float64(J)
    twoJ_round = round(twoJ_float)
    isapprox(twoJ_float, twoJ_round; atol=1e-12, rtol=0.0) ||
        throw(ArgumentError("Spin J must be an integer or half-integer, got $J"))
    return Int(twoJ_round)
end

"""
    wigner_character_so3(J::Real, theta::Real) -> Float64

Evaluate the SO(3)/SU(2) Wigner character
`χ^(J)(θ) = Re ∑_{M = -J}^{J} exp(i M θ)` for integer or half-integer `J ≥ 0`.
At `theta == 0.0`, returns exact `Float64(2 * J + 1)`.
"""
function wigner_character_so3(J::Real, theta::Real)::Float64
    twoJ = _validate_spin(J)
    isfinite(theta) || throw(ArgumentError("Angle theta must be finite, got $theta"))
    theta_f = Float64(theta)
    if theta_f == 0.0
        return Float64(twoJ + 1)
    end
    acc = 0.0
    for twoM in -twoJ:2:twoJ
        M = 0.5 * twoM
        acc += cos(M * theta_f)
    end
    return acc
end

"""
    wigner_souriau_partition_function(energies, spins, T, omega)
    wigner_souriau_partition_function(energies, spins, T, omega_scalar::Real)
    wigner_souriau_partition_function(T, omega; energies=[0.0], spins=[0.0])

Compute the Souriau-Gibbs Massieu-Planck thermodynamic ensemble over Wigner
spin multiplets `(E_i, J_i)` at temperature `T > 0` and cranking angular
velocity vector `omega ∈ ℝ³`.

Returns a `NamedTuple`:
`(Z, psi, mean_energy, mean_spin, mean_spin_vec, entropy, beta)`.
"""
function wigner_souriau_partition_function(
    energies::AbstractVector{<:Real},
    spins::AbstractVector{<:Real},
    T::Real,
    omega::AbstractVector{<:Real},
)
    (isfinite(T) && T > 0) || throw(DomainError(T, "Temperature T must be finite and strictly positive"))
    n_levels = length(energies)
    n_levels >= 1 || throw(ArgumentError("energies must be non-empty"))
    length(spins) == n_levels ||
        throw(ArgumentError("energies and spins must have equal length ($(n_levels) != $(length(spins)))"))
    length(omega) == 3 ||
        throw(ArgumentError("omega must be a 3-vector, got length $(length(omega))"))

    all(isfinite, energies) || throw(ArgumentError("All energies must be finite"))
    all(isfinite, omega) || throw(ArgumentError("All omega components must be finite"))

    twoJ_list = [_validate_spin(J) for J in spins]
    beta = 1.0 / Float64(T)
    omega_vec = Float64[Float64(omega[1]), Float64(omega[2]), Float64(omega[3])]
    omega_mag = norm(omega_vec)

    total_states = sum(twoJ + 1 for twoJ in twoJ_list)
    x_vals = Vector{Float64}(undef, total_states)
    E_vals = Vector{Float64}(undef, total_states)
    M_vals = Vector{Float64}(undef, total_states)

    idx = 1
    for i in 1:n_levels
        E_i = Float64(energies[i])
        twoJ = twoJ_list[i]
        for twoM in -twoJ:2:twoJ
            M = 0.5 * twoM
            x_vals[idx] = -beta * (E_i - omega_mag * M)
            E_vals[idx] = E_i
            M_vals[idx] = M
            idx += 1
        end
    end

    # Log-sum-exp stabilization for strictly positive Z and well-conditioned entropy
    x_max = maximum(x_vals)
    exp_shifted = Vector{Float64}(undef, total_states)
    sum_shifted = 0.0
    for k in 1:total_states
        v = exp(x_vals[k] - x_max)
        exp_shifted[k] = v
        sum_shifted += v
    end

    log_sum_shifted = log(sum_shifted)
    psi = x_max + log_sum_shifted
    Z = exp(psi)

    inv_sum = 1.0 / sum_shifted
    mean_E = 0.0
    mean_J = 0.0
    entropy_shift = 0.0
    for k in 1:total_states
        p_k = exp_shifted[k] * inv_sum
        mean_E += p_k * E_vals[k]
        mean_J += p_k * M_vals[k]
        if p_k > 0.0
            entropy_shift -= p_k * (x_vals[k] - x_max)
        end
    end
    # Since x_k - x_max <= 0, both log_sum_shifted and entropy_shift are >= 0;
    # algebraically identical to psi + beta * (mean_E - omega_mag * mean_J).
    entropy = log_sum_shifted + entropy_shift

    mean_J_vec = omega_mag > 0.0 ? (mean_J / omega_mag) .* omega_vec : zeros(Float64, 3)

    return (
        Z = Z,
        psi = psi,
        mean_energy = mean_E,
        mean_spin = mean_J,
        mean_spin_vec = mean_J_vec,
        entropy = entropy,
        beta = beta,
    )
end

function wigner_souriau_partition_function(
    energies::AbstractVector{<:Real},
    spins::AbstractVector{<:Real},
    T::Real,
    omega_scalar::Real,
)
    isfinite(omega_scalar) || throw(ArgumentError("omega_scalar must be finite, got $omega_scalar"))
    return wigner_souriau_partition_function(energies, spins, T, [0.0, 0.0, Float64(omega_scalar)])
end

function wigner_souriau_partition_function(
    T::Real,
    omega::AbstractVector{<:Real};
    energies::AbstractVector{<:Real} = [0.0],
    spins::AbstractVector{<:Real} = [0.0],
)
    return wigner_souriau_partition_function(energies, spins, T, omega)
end

"""
    inonu_wigner_e2_contraction(delta_pairing; omega_reg=[2.0, 3.5], tol=0.5, M_input=nothing)

Perform the Inonu-Wigner `so(3) -> e(2)` Lie-algebra contraction at scale
`delta_pairing` together with complex Schur + Sylvester Drazin core-radical
splitting of the QRPA stability matrix `M`.

Returns a `NamedTuple`:
`(M, M_D, P_core, Q_rad, M_core, N_rad, commutator, commutator_norm, radical_sq_norm, rank_core, delta_pairing)`.
"""
function inonu_wigner_e2_contraction(
    delta_pairing::Real;
    omega_reg::AbstractVector{<:Real} = [2.0, 3.5],
    tol::Real = 0.5,
    M_input::Union{Nothing, AbstractMatrix{<:Real}} = nothing,
)
    isfinite(delta_pairing) || throw(ArgumentError("delta_pairing must be finite, got $delta_pairing"))
    (isfinite(tol) && tol >= 0) || throw(DomainError(tol, "tol must be finite and non-negative"))

    delta = Float64(delta_pairing)
    tol_f = Float64(tol)

    # Antisymmetric so(3) rotation generators satisfying [Lx, Ly] = Lz
    Lx = [0.0  0.0  0.0;
          0.0  0.0 -1.0;
          0.0  1.0  0.0]
    Ly = [ 0.0  0.0  1.0;
           0.0  0.0  0.0;
          -1.0  0.0  0.0]
    Px = delta * Lx
    Py = delta * Ly
    commutator = Px * Py - Py * Px
    commutator_norm = norm(commutator)

    local M::Matrix{Float64}
    if M_input === nothing
        all(isfinite, omega_reg) || throw(ArgumentError("All omega_reg entries must be finite"))
        n_reg = length(omega_reg)
        n = n_reg + 2
        M = zeros(Float64, n, n)
        for i in 1:n_reg
            M[i, i] = Float64(omega_reg[i])
        end
        M[n_reg + 1, n_reg + 2] = 1.0
        M[n_reg + 2, n_reg + 1] = delta^2
    else
        nrows, ncols = size(M_input)
        (nrows >= 1 && nrows == ncols) ||
            throw(ArgumentError("M_input must be a non-empty square matrix, got size $(size(M_input))"))
        all(isfinite, M_input) || throw(ArgumentError("All M_input entries must be finite"))
        M = Matrix{Float64}(Float64.(M_input))
    end

    n = size(M, 1)
    F = schur(ComplexF64.(M))
    select = abs.(F.values) .> tol_f
    rank_core = count(select)

    local P_core::Matrix{Float64}
    local M_D::Matrix{Float64}

    if rank_core == 0
        P_core = zeros(Float64, n, n)
        M_D = zeros(Float64, n, n)
    elseif rank_core == n
        P_core = Matrix{Float64}(I, n, n)
        M_D = real.(F.Z * (F.T \ F.Z'))
    else
        F_ord = ordschur(F, select)
        k = rank_core
        T11 = F_ord.T[1:k, 1:k]
        T12 = F_ord.T[1:k, (k + 1):n]
        T22 = F_ord.T[(k + 1):n, (k + 1):n]

        # Solve T11 * Y - Y * T22 + T12 = 0 via sylvester(T11, -T22, T12)
        Y = sylvester(T11, -T22, T12)

        P_T = zeros(ComplexF64, n, n)
        for i in 1:k
            P_T[i, i] = 1.0 + 0.0im
        end
        P_T[1:k, (k + 1):n] .= -Y

        T11_inv = inv(T11)
        D_T = zeros(ComplexF64, n, n)
        D_T[1:k, 1:k] .= T11_inv
        D_T[1:k, (k + 1):n] .= -(T11_inv * Y)

        Z = F_ord.Z
        P_core = real.(Z * P_T * Z')
        M_D = real.(Z * D_T * Z')
    end

    Q_rad = Matrix{Float64}(I, n, n) - P_core
    M_core = M * P_core
    N_rad = M * Q_rad
    radical_sq_norm = norm(N_rad * N_rad)

    return (
        M = M,
        M_D = M_D,
        P_core = P_core,
        Q_rad = Q_rad,
        M_core = M_core,
        N_rad = N_rad,
        commutator = commutator,
        commutator_norm = commutator_norm,
        radical_sq_norm = radical_sq_norm,
        rank_core = rank_core,
        delta_pairing = delta,
    )
end

"""
    extract_pauli_lubanski_casimirs(P, W; omega=1.0, I_TV_inv=nothing)
    extract_pauli_lubanski_casimirs(M, c, J_vec; omega=1.0, I_TV_inv=nothing)
    extract_pauli_lubanski_casimirs(M, c, J_vec, N_rad, J_symp, p_trial)

Compute the Poincare Casimir invariants `C1 = P₀² - P₁² - P₂² - P₃²`,
`C2 = W₁² + W₂² + W₃² - W₀²`, spin ratio `J_sq = C2 / C1`, and Thouless-Valatin
moment of inertia `I_TV`.

Returns a `NamedTuple`: `(C1, C2, I_TV, J_sq, P, W)`.
"""
function extract_pauli_lubanski_casimirs(
    P::AbstractVector{<:Real},
    W::AbstractVector{<:Real};
    omega::Union{Real, AbstractVector{<:Real}} = 1.0,
    I_TV_inv::Union{Nothing, Real} = nothing,
)
    length(P) == 4 || throw(ArgumentError("4-momentum P must have length 4, got $(length(P))"))
    length(W) == 4 || throw(ArgumentError("Pauli-Lubanski 4-vector W must have length 4, got $(length(W))"))
    all(isfinite, P) || throw(ArgumentError("All components of P must be finite"))
    all(isfinite, W) || throw(ArgumentError("All components of W must be finite"))

    P4 = Float64[Float64(P[1]), Float64(P[2]), Float64(P[3]), Float64(P[4])]
    W4 = Float64[Float64(W[1]), Float64(W[2]), Float64(W[3]), Float64(W[4])]

    C1 = P4[1]^2 - P4[2]^2 - P4[3]^2 - P4[4]^2
    C1 != 0.0 || throw(DomainError(C1, "First Poincare Casimir C1 must be nonzero to form C2 / C1"))

    C2 = W4[2]^2 + W4[3]^2 + W4[4]^2 - W4[1]^2
    J_sq = C2 / C1

    local I_TV::Float64
    if I_TV_inv !== nothing
        isfinite(I_TV_inv) || throw(ArgumentError("I_TV_inv must be finite, got $I_TV_inv"))
        I_TV_inv != 0 || throw(DomainError(I_TV_inv, "I_TV_inv must be nonzero"))
        I_TV = 1.0 / Float64(I_TV_inv)
    else
        local omega_mag::Float64
        if omega isa Real
            isfinite(omega) || throw(ArgumentError("omega must be finite, got $omega"))
            omega_mag = Float64(omega)
        else
            !isempty(omega) || throw(ArgumentError("omega vector must be non-empty"))
            all(isfinite, omega) || throw(ArgumentError("All omega components must be finite"))
            omega_mag = norm(Float64.(collect(omega)))
        end
        omega_mag > 0.0 || throw(DomainError(omega_mag, "omega magnitude must be strictly positive"))
        I_TV = sqrt(max(0.0, J_sq)) / omega_mag
    end

    return (
        C1 = C1,
        C2 = C2,
        I_TV = I_TV,
        J_sq = J_sq,
        P = P4,
        W = W4,
    )
end

function extract_pauli_lubanski_casimirs(
    M::Real,
    c::Real,
    J_vec::AbstractVector{<:Real};
    omega::Union{Real, AbstractVector{<:Real}} = 1.0,
    I_TV_inv::Union{Nothing, Real} = nothing,
)
    isfinite(M) || throw(ArgumentError("M must be finite, got $M"))
    isfinite(c) || throw(ArgumentError("c must be finite, got $c"))
    length(J_vec) == 3 || throw(ArgumentError("J_vec must have length 3, got $(length(J_vec))"))
    all(isfinite, J_vec) || throw(ArgumentError("All components of J_vec must be finite"))

    Mc = Float64(M) * Float64(c)
    P4 = [Mc, 0.0, 0.0, 0.0]
    W4 = [0.0, Mc * Float64(J_vec[1]), Mc * Float64(J_vec[2]), Mc * Float64(J_vec[3])]
    return extract_pauli_lubanski_casimirs(P4, W4; omega=omega, I_TV_inv=I_TV_inv)
end

function extract_pauli_lubanski_casimirs(
    M::Real,
    c::Real,
    J_vec::AbstractVector{<:Real},
    N_rad::AbstractMatrix{<:Real},
    J_symp::AbstractMatrix{<:Real},
    p_trial::AbstractVector{<:Real},
)
    n = length(p_trial)
    n >= 1 || throw(ArgumentError("p_trial must be non-empty"))
    size(N_rad) == (n, n) ||
        throw(ArgumentError("N_rad must be $(n)×$(n), got $(size(N_rad))"))
    size(J_symp) == (n, n) ||
        throw(ArgumentError("J_symp must be $(n)×$(n), got $(size(J_symp))"))
    all(isfinite, N_rad) || throw(ArgumentError("All entries of N_rad must be finite"))
    all(isfinite, J_symp) || throw(ArgumentError("All entries of J_symp must be finite"))
    all(isfinite, p_trial) || throw(ArgumentError("All entries of p_trial must be finite"))

    p_f = Float64.(collect(p_trial))
    N_f = Float64.(Matrix(N_rad))
    J_f = Float64.(Matrix(J_symp))
    I_TV_inv = dot(p_f, J_f * (N_f * p_f))
    I_TV_inv != 0.0 ||
        throw(DomainError(I_TV_inv, "Symplectic radical pairing p_trial' * J_symp * N_rad * p_trial must be nonzero"))

    return extract_pauli_lubanski_casimirs(M, c, J_vec; I_TV_inv=I_TV_inv)
end

end # module WignerCharacterQRPA

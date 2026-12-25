# krein_real_tensor_bridge.jl
# Real Krein-Majorana packing Phi_KM : M_{2N}(C) -> M_{4N}(R), complex structure J_R,
# particle-hole involution C_R, and HFB density / Hamiltonian residual verification.
#
# Lean contract:
#   - InfoGeometry.Nuclear.RelativisticNambuPeirceKreinRHB (nambu_density_ph_sym_and_idem)
#   - InfoGeometry.Nuclear.SymmetryAdaptedCayleyMetriplectic

module KreinRealTensorBridge

using LinearAlgebra

export krein_pack, krein_unpack, krein_complex_structure,
       nambu_ph_involution_complex, krein_ph_involution_real,
       hfb_density_complex, hfb_hamiltonian_complex,
       pack_symmetry_nambu, verify_krein_residuals

"""
    krein_pack(X::AbstractMatrix{<:Number}) -> Matrix{Float64}

Real Krein-Majorana embedding Phi_KM(A + i B) = [A  -B; B  A] in M_{2m}(R)
for X = A + i B in M_m(C) (m = 2N for Nambu-Gorkov HFB matrices).
Satisfies Phi_KM(X * Y) = Phi_KM(X) * Phi_KM(Y) and Phi_KM(X') = Phi_KM(X)^T.
"""
function krein_pack(X::AbstractMatrix{<:Number})::Matrix{Float64}
    m, n = size(X)
    m == n || throw(DimensionMismatch("krein_pack requires a square matrix, got $(size(X))"))
    A = Float64.(real.(X))
    B = Float64.(imag.(X))
    out = Matrix{Float64}(undef, 2m, 2m)
    @inbounds begin
        out[1:m, 1:m] .= A
        out[1:m, (m + 1):2m] .= -B
        out[(m + 1):2m, 1:m] .= B
        out[(m + 1):2m, (m + 1):2m] .= A
    end
    return out
end

"""
    krein_unpack(R::AbstractMatrix{<:Real}) -> Matrix{ComplexF64}

Inverse of Phi_KM extracting A + i B from the first block column of R in M_{2m}(R).
"""
function krein_unpack(R::AbstractMatrix{<:Real})::Matrix{ComplexF64}
    twom, twon = size(R)
    (twom == twon && iseven(twom)) ||
        throw(DimensionMismatch("krein_unpack requires an even-dimensional square matrix, got $(size(R))"))
    m = twom ÷ 2
    A = Float64.(view(R, 1:m, 1:m))
    B = Float64.(view(R, (m + 1):twom, 1:m))
    return complex.(A, B)
end

"""
    krein_complex_structure(m::Int) -> Matrix{Float64}

Real complex-structure matrix J_R = Phi_KM(i I_m) = [0 -I_m; I_m 0] in M_{2m}(R),
satisfying J_R^2 = -I_{2m} and J_R^T = -J_R. For 2N x 2N Nambu space, pass m = 2N.
"""
function krein_complex_structure(m::Int)::Matrix{Float64}
    m > 0 || throw(ArgumentError("dimension m must be positive"))
    J = zeros(Float64, 2m, 2m)
    @inbounds for i in 1:m
        J[i, m + i] = -1.0
        J[m + i, i] = 1.0
    end
    return J
end

"""
    nambu_ph_involution_complex(N::Int) -> Matrix{Float64}

Nambu-space particle-hole flip tau_x = [0 I_N; I_N 0] in M_{2N}(R).
"""
function nambu_ph_involution_complex(N::Int)::Matrix{Float64}
    N > 0 || throw(ArgumentError("N must be positive"))
    tx = zeros(Float64, 2N, 2N)
    @inbounds for i in 1:N
        tx[i, N + i] = 1.0
        tx[N + i, i] = 1.0
    end
    return tx
end

"""
    krein_ph_involution_real(N::Int) -> Matrix{Float64}

Real Krein-Majorana particle-hole involution C_R = diag(tau_x, -tau_x) in M_{4N}(R),
satisfying C_R^2 = I_{4N}, C_R * J_R = -J_R * C_R, and C_R * Phi_KM(R_C) * C_R = I - Phi_KM(R_C).
"""
function krein_ph_involution_real(N::Int)::Matrix{Float64}
    tx = nambu_ph_involution_complex(N)
    C_R = zeros(Float64, 4N, 4N)
    C_R[1:2N, 1:2N] .= tx
    C_R[(2N + 1):4N, (2N + 1):4N] .= -tx
    return C_R
end

"""
    hfb_density_complex(rho, kappa) -> Matrix{ComplexF64}

Constructs the 2N x 2N complex generalized HFB density
R_C = [rho  kappa; -conj(kappa)  I - conj(rho)].
"""
function hfb_density_complex(rho::AbstractMatrix{<:Number}, kappa::AbstractMatrix{<:Number})::Matrix{ComplexF64}
    N = size(rho, 1)
    size(rho) == (N, N) && size(kappa) == (N, N) ||
        throw(DimensionMismatch("rho $(size(rho)) and kappa $(size(kappa)) must be N x N"))
    R_C = Matrix{ComplexF64}(undef, 2N, 2N)
    R_C[1:N, 1:N] .= ComplexF64.(rho)
    R_C[1:N, (N + 1):2N] .= ComplexF64.(kappa)
    R_C[(N + 1):2N, 1:N] .= -conj.(ComplexF64.(kappa))
    R_C[(N + 1):2N, (N + 1):2N] .= Matrix{ComplexF64}(I, N, N) .- conj.(ComplexF64.(rho))
    return R_C
end

"""
    hfb_hamiltonian_complex(h, delta, lambda::Real=0.0) -> Matrix{ComplexF64}

Constructs the 2N x 2N complex HFB quasiparticle Hamiltonian
H_C = [h - lambda*I  delta; -conj(delta)  -conj(h - lambda*I)].
"""
function hfb_hamiltonian_complex(h::AbstractMatrix{<:Number}, delta::AbstractMatrix{<:Number},
                                 lambda::Real=0.0)::Matrix{ComplexF64}
    N = size(h, 1)
    size(h) == (N, N) && size(delta) == (N, N) ||
        throw(DimensionMismatch("h $(size(h)) and delta $(size(delta)) must be N x N"))
    h_shift = ComplexF64.(h) .- Float64(lambda) .* Matrix{ComplexF64}(I, N, N)
    H_C = Matrix{ComplexF64}(undef, 2N, 2N)
    H_C[1:N, 1:N] .= h_shift
    H_C[1:N, (N + 1):2N] .= ComplexF64.(delta)
    H_C[(N + 1):2N, 1:N] .= -conj.(ComplexF64.(delta))
    H_C[(N + 1):2N, (N + 1):2N] .= -conj.(h_shift)
    return H_C
end

"""
    pack_symmetry_nambu(Pi_N::AbstractMatrix{<:Number}) -> Matrix{Float64}

Embeds a single-particle symmetry operator Pi_N in M_N(C) into the 4N x 4N real
Krein-Majorana space as Phi_KM(diag(Pi_N, conj(Pi_N))).
"""
function pack_symmetry_nambu(Pi_N::AbstractMatrix{<:Number})::Matrix{Float64}
    N = size(Pi_N, 1)
    size(Pi_N, 2) == N || throw(DimensionMismatch("symmetry operator must be square"))
    Pi_C = zeros(ComplexF64, 2N, 2N)
    Pi_C[1:N, 1:N] .= ComplexF64.(Pi_N)
    Pi_C[(N + 1):2N, (N + 1):2N] .= conj.(ComplexF64.(Pi_N))
    return krein_pack(Pi_C)
end

"""
    verify_krein_residuals(R_km, H_km)

Computes exact Frobenius-norm residuals for symmetry, idempotency, particle-hole
duality, J_R commutation, and Krein-Majorana block structure.
"""
function verify_krein_residuals(R_km::AbstractMatrix{<:Real}, H_km::AbstractMatrix{<:Real})
    fourN = size(R_km, 1)
    (size(R_km) == (fourN, fourN) && size(H_km) == (fourN, fourN) && mod(fourN, 4) == 0) ||
        throw(DimensionMismatch("expected 4N x 4N square matrices, got $(size(R_km)) and $(size(H_km))"))
    N = fourN ÷ 4
    twoN = 2N
    J_R = krein_complex_structure(twoN)
    C_R = krein_ph_involution_real(N)
    I4N = Matrix{Float64}(I, fourN, fourN)

    sym_err = norm(R_km .- transpose(R_km))
    idem_err = norm(R_km * R_km .- R_km)
    ph_density_err = norm(C_R * R_km * C_R .- (I4N .- R_km))
    ph_ham_err = norm(C_R * H_km * C_R .+ H_km)
    comm_JR_R_err = norm(J_R * R_km .- R_km * J_R)
    comm_JR_H_err = norm(J_R * H_km .- H_km * J_R)

    km_struct_R = norm(R_km[1:twoN, 1:twoN] .- R_km[(twoN+1):fourN, (twoN+1):fourN]) +
                  norm(R_km[1:twoN, (twoN+1):fourN] .+ R_km[(twoN+1):fourN, 1:twoN])

    return (
        symmetry_err = sym_err,
        idempotency_err = idem_err,
        ph_density_err = ph_density_err,
        ph_ham_err = ph_ham_err,
        commute_JR_R_err = comm_JR_R_err,
        commute_JR_H_err = comm_JR_H_err,
        km_structure_err = km_struct_R,
    )
end

end # module KreinRealTensorBridge

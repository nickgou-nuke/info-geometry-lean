# ge64_hfb_grassmann.jl
# Native LinearAlgebra Grassmannian O(2N)/U(N) Cayley-retraction primitives,
# Thouless parameterization, Parlett-Reid Pfaffian, and Robledo Pfaffian overlaps.
#
# Lean contract:
#   - InfoGeometry.Canonical.FermionicSlaterBitmaskCARBridge (hfbDensity_idempotent_iff)
#   - InfoGeometry.OperatorAlgebra.MatrixCayleyGeometry

module Ge64HFBGrassmann

using LinearAlgebra

export cayley_orthogonal, cayley_retract,
       thouless_matrix_from_uv, hfb_densities_from_thouless,
       parlett_reid_pfaffian, robledo_thouless_overlap, robledo_bogoliubov_overlap

"""
    cayley_orthogonal(Omega::AbstractMatrix{<:Real}) -> Matrix{Float64}

Cayley transform U = (I - Omega)(I + Omega)^{-1} in SO(n) for skew-symmetric Omega (Omega^T = -Omega).
"""
function cayley_orthogonal(Omega::AbstractMatrix{<:Real})::Matrix{Float64}
    n, m = size(Omega)
    n == m || throw(DimensionMismatch("Omega must be square"))
    skew_err = norm(Omega .+ transpose(Omega))
    skew_err <= 1e-10 * max(1.0, norm(Omega)) ||
        throw(ArgumentError("Omega must be skew-symmetric (||Omega + Omega^T|| = $skew_err)"))
    Om = 0.5 .* (Float64.(Omega) .- transpose(Float64.(Omega)))
    In = Matrix{Float64}(I, n, n)
    # Since (I - Om) and (I + Om) commute, (I + Om) \ (I - Om) == (I - Om) * inv(I + Om).
    F = lu(In .+ Om)
    return F \ (In .- Om)
end

"""
    cayley_retract(R::AbstractMatrix{<:Real}, Omega::AbstractMatrix{<:Real})

Applies exact Cayley conjugation R_next = U * R * U^T where U = (I - Omega)(I + Omega)^{-1},
preserving symmetry, idempotency, and all symmetries commuting with R and Omega.
"""
function cayley_retract(R::AbstractMatrix{<:Real}, Omega::AbstractMatrix{<:Real})
    U = cayley_orthogonal(Omega)
    R_next = U * Float64.(R) * transpose(U)
    return (R_next = R_next, U = U)
end

"""
    thouless_matrix_from_uv(U::AbstractMatrix{<:Number}, V::AbstractMatrix{<:Number}) -> Matrix{ComplexF64}

Computes the skew-symmetric Thouless matrix Z = -(U^dagger)^{-1} V^dagger for Bogoliubov
coefficients (U, V) satisfying U^dagger U + V^dagger V = I, U^T V + V^T U = 0.
"""
function thouless_matrix_from_uv(U::AbstractMatrix{<:Number}, V::AbstractMatrix{<:Number})::Matrix{ComplexF64}
    N = size(U, 1)
    size(U) == (N, N) && size(V) == (N, N) ||
        throw(DimensionMismatch("U and V must be square of equal dimension"))
    Uc = ComplexF64.(U)
    Vc = ComplexF64.(V)
    Z = -(adjoint(Uc) \ adjoint(Vc))
    return 0.5 .* (Z .- transpose(Z))
end

"""
    hfb_densities_from_thouless(Z::AbstractMatrix{<:Number}) -> (rho, kappa)

Normalized HFB density rho = Z (I + Z^dagger Z)^{-1} Z^dagger and pairing tensor
kappa = Z (I + Z^dagger Z)^{-1} for a skew-symmetric Thouless matrix Z.
"""
function hfb_densities_from_thouless(Z::AbstractMatrix{<:Number})
    M, N = size(Z)
    M == N || throw(DimensionMismatch("Z must be square"))
    Zc = ComplexF64.(Z)
    G = inv(Matrix{ComplexF64}(I, M, M) .+ adjoint(Zc) * Zc)
    rho = Zc * G * adjoint(Zc)
    kappa = Zc * G
    rho = 0.5 .* (rho .+ adjoint(rho))
    kappa = 0.5 .* (kappa .- transpose(kappa))
    return (rho = rho, kappa = kappa)
end

"""
    parlett_reid_pfaffian(A0::AbstractMatrix{T}) where {T<:Number}

Exact O(n^3) Parlett-Reid Pfaffian with skew-symmetric pivoting: Pf(A)^2 = det(A).
Returns 0 for odd dimension.
"""
function parlett_reid_pfaffian(A0::AbstractMatrix{T}) where {T<:Number}
    n, m = size(A0)
    n == m || throw(DimensionMismatch("Pfaffian requires a square matrix"))
    isodd(n) && return zero(float(T))
    n == 0 && return one(float(T))
    A = Matrix{float(T)}(0.5 .* (A0 .- transpose(A0)))
    pf = one(float(T))
    @inbounds for k in 1:2:(n - 1)
        # Complete-like column pivot on row k -> largest |A[i, k]| for i > k
        kp = k + argmax(abs.(view(A, (k + 1):n, k)))
        if kp != k + 1
            for c in 1:n
                A[k + 1, c], A[kp, c] = A[kp, c], A[k + 1, c]
            end
            for r in 1:n
                A[r, k + 1], A[r, kp] = A[r, kp], A[r, k + 1]
            end
            pf = -pf
        end
        piv = A[k, k + 1]
        iszero(piv) && return zero(float(T))
        pf *= piv
        if k + 2 <= n
            tau = A[k, (k + 2):n] ./ piv
            col = A[(k + 2):n, k + 1]
            A[(k + 2):n, (k + 2):n] .+= tau * transpose(col) .- col * transpose(tau)
        end
    end
    return pf
end

"""
    robledo_thouless_overlap(Z1, Z2)

Exact Robledo Pfaffian overlap between unnormalized Thouless vacua |Phi(Z1)> and |Phi(Z2)>:
  <Phi(Z1) | Phi(Z2)> = (-1)^{M(M+1)/2} Pf([Z2  -I; I  -conj(Z1)]).
"""
function robledo_thouless_overlap(Z1::AbstractMatrix{<:Number}, Z2::AbstractMatrix{<:Number})
    M = size(Z1, 1)
    size(Z1) == (M, M) && size(Z2) == (M, M) ||
        throw(DimensionMismatch("Thouless matrices must have equal square dimensions"))
    T = promote_type(eltype(Z1), eltype(Z2), Float64)
    B = zeros(T, 2M, 2M)
    IM = Matrix{T}(I, M, M)
    B[1:M, 1:M] .= T.(Z2)
    B[1:M, (M + 1):2M] .= -IM
    B[(M + 1):2M, 1:M] .= IM
    B[(M + 1):2M, (M + 1):2M] .= -conj.(T.(Z1))
    sgn = iseven((M * (M + 1)) ÷ 2) ? 1 : -1
    return sgn * parlett_reid_pfaffian(B)
end

"""
    robledo_bogoliubov_overlap(U1, V1, U2, V2)

Normalized Bogoliubov quasiparticle vacuum overlap <Phi_1 | Phi_2> via Robledo's
Pfaffian formula for canonical (U_k, V_k) transformations (including zero-mode
regularization via Thouless normalization factors).
"""
function robledo_bogoliubov_overlap(U1::AbstractMatrix{<:Number}, V1::AbstractMatrix{<:Number},
                                    U2::AbstractMatrix{<:Number}, V2::AbstractMatrix{<:Number})
    M = size(U1, 1)
    Z1 = thouless_matrix_from_uv(U1, V1)
    Z2 = thouless_matrix_from_uv(U2, V2)
    raw = robledo_thouless_overlap(Z1, Z2)
    n1 = real(robledo_thouless_overlap(Z1, Z1))
    n2 = real(robledo_thouless_overlap(Z2, Z2))
    (n1 > 0 && n2 > 0) || return zero(ComplexF64)
    return raw / sqrt(n1 * n2)
end

end # module Ge64HFBGrassmann

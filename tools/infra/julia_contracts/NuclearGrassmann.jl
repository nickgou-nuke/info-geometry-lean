# NuclearGrassmann.jl
# Three-tier fermionic many-body kernels (collective rotor, bitmask CI, Thouless/Pfaffian).
# Lean contract: InfoGeometry.Canonical.FermionicSlaterBitmaskCARBridge
#   car_number_hole_idempotents : N^2 = N, Nh^2 = Nh, N + Nh = 1, N*Nh = 0, Nh*N = 0
#   hfbDensity_idempotent_iff   : [[rho, kappa], [-conj(kappa), 1 - conj(rho)]] is idempotent
#                                 iff rho - rho^2 = -kappa*conj(kappa) and rho*kappa = kappa*conj(rho)
# The bitmask operators, Pfaffian and Thouless overlaps below are numerical code; they are
# cross-checked against brute-force Fock-space linear algebra in test_nuclear_grassmann.jl,
# not proved in Lean.

module NuclearGrassmann

using LinearAlgebra

# -----------------------------------------------------------------------------
# Tier 1: collective rotor in Cl(3,0) via Grassmann.jl
# -----------------------------------------------------------------------------
module CollectiveRotor

using LinearAlgebra
using Grassmann
export ChiralTripod, chiral_volume, plane_rotor_rotate

const ROTOR_SPACE = Grassmann.ℝ3

struct ChiralTripod
    jp::Vector{Float64}
    jn::Vector{Float64}
    Rcore::Vector{Float64}
end

"Oriented volume jp ⋅ (jn × Rcore), the pseudoscalar coefficient of jp ∧ jn ∧ Rcore."
function chiral_volume(t::ChiralTripod)
    (length(t.jp) == 3 && length(t.jn) == 3 && length(t.Rcore) == 3) ||
        throw(DimensionMismatch("the chiral tripod vectors must have dimension 3"))
    vp = Grassmann.Chain{ROTOR_SPACE,1,Float64}(Float64.(t.jp))
    vn = Grassmann.Chain{ROTOR_SPACE,1,Float64}(Float64.(t.jn))
    vr = Grassmann.Chain{ROTOR_SPACE,1,Float64}(Float64.(t.Rcore))
    return Float64(only(Grassmann.value(vp ∧ vn ∧ vr)))
end

"""
    plane_rotor_rotate(v, i, j, θ)

Sandwich R v R̃ with R = exp(-θ/2 e_i e_j): rotation by θ in the oriented (e_i, e_j)
plane, e_i ↦ cos θ e_i + sin θ e_j.
"""
function plane_rotor_rotate(v::AbstractVector{<:Real}, i::Int, j::Int, θ::Real)
    length(v) == 3 || throw(DimensionMismatch("the rotor space has dimension 3"))
    (1 <= i <= 3 && 1 <= j <= 3 && i != j) ||
        throw(ArgumentError("rotor indices must be distinct elements of 1:3"))

    vector = Grassmann.Chain{ROTOR_SPACE,1,Float64}(Float64.(v))
    ei = Grassmann.getbasis(ROTOR_SPACE, UInt64(1) << (i - 1))
    ej = Grassmann.getbasis(ROTOR_SPACE, UInt64(1) << (j - 1))
    bivector = ei * ej
    rotor = cos(Float64(θ) / 2) - sin(Float64(θ) / 2) * bivector

    # Grassmann's `>>>` is y*x*clifford(y). Normalize by the scalar reverse norm
    # so the returned action is independent of a nonzero rotor rescaling.
    rotated = rotor >>> vector
    norm2 = Grassmann.value(Grassmann.scalar(Grassmann.reverse(rotor) * rotor))
    iszero(norm2) && throw(DomainError(norm2, "rotor has zero scalar reverse-norm"))
    normalized = Grassmann.Chain{ROTOR_SPACE,1,Float64}(Grassmann.value(rotated / norm2))
    return collect(Grassmann.value(normalized))
end

end # module CollectiveRotor

# -----------------------------------------------------------------------------
# Tier 2: fixed-particle-number Slater determinants as UInt64 bitmasks
# Orbital k (1-based) is bit k-1. Ordering convention: |n⟩ = (c_1†)^{n_1} ⋯ (c_M†)^{n_M} |0⟩,
# so c_k and c_k† pick up (-1)^{#occupied orbitals below k}.
# -----------------------------------------------------------------------------
module ShellModelBitmask

export slater_basis, annihilate, create, hop_fermion, two_body_interaction

"""
    slater_basis(M, A; max_dim = 50_000_000)

All A-particle Slater determinants in M ≤ 64 orbitals, in increasing bitmask order,
generated directly by Gosper's next-combination step (cost ∝ binomial(M, A), not 2^M).
"""
function slater_basis(M::Int, A::Int; max_dim::Integer = 50_000_000)
    0 <= M <= 64 || throw(ArgumentError("bitmask encoding requires 0 ≤ M ≤ 64"))
    0 <= A <= M || return UInt64[]
    d = binomial(big(M), big(A))
    d <= max_dim || throw(ArgumentError("binomial($M, $A) = $d exceeds max_dim = $max_dim"))
    basis = Vector{UInt64}(undef, Int(d))
    if A == 0
        basis[1] = UInt64(0)
        return basis
    end
    x = (UInt128(1) << A) - 1          # UInt128 so that M = 64 does not overflow
    limit = UInt128(1) << M
    k = 0
    while x < limit
        k += 1
        basis[k] = UInt64(x)
        u = x & (-x)                   # lowest set bit (two's complement on UInt128)
        v = x + u
        x = v + (((v ⊻ x) ÷ u) >> 2)
    end
    @assert k == length(basis)
    return basis
end

@inline below_parity(state::UInt64, k::Int) =
    isodd(count_ones(state & ((UInt64(1) << (k - 1)) - UInt64(1)))) ? Int8(-1) : Int8(1)

"c_k |state⟩ = phase |new⟩ (phase 0 if orbital k is empty)."
@inline function annihilate(state::UInt64, k::Int)
    m = UInt64(1) << (k - 1)
    (state & m == 0) && return (UInt64(0), Int8(0))
    return (state ⊻ m, below_parity(state, k))
end

"c_k† |state⟩ = phase |new⟩ (phase 0 if orbital k is occupied)."
@inline function create(state::UInt64, k::Int)
    m = UInt64(1) << (k - 1)
    (state & m != 0) && return (UInt64(0), Int8(0))
    return (state | m, below_parity(state, k))
end

"c_p† c_q |state⟩, operators applied right to left (p == q gives the number operator)."
@inline function hop_fermion(state::UInt64, p::Int, q::Int)
    s1, f1 = annihilate(state, q)
    f1 == 0 && return (UInt64(0), Int8(0))
    s2, f2 = create(s1, p)
    f2 == 0 && return (UInt64(0), Int8(0))
    return (s2, f1 * f2)
end

"""
    two_body_interaction(state, p, q, r, s)

c_p† c_q† c_s c_r |state⟩, applied strictly right to left (c_r first). Unlike composing two
hops, this has no missing δ_{qr} term.
"""
@inline function two_body_interaction(state::UInt64, p::Int, q::Int, r::Int, s::Int)
    s1, f1 = annihilate(state, r);  f1 == 0 && return (UInt64(0), Int8(0))
    s2, f2 = annihilate(s1, s);     f2 == 0 && return (UInt64(0), Int8(0))
    s3, f3 = create(s2, q);         f3 == 0 && return (UInt64(0), Int8(0))
    s4, f4 = create(s3, p);         f4 == 0 && return (UInt64(0), Int8(0))
    return (s4, f1 * f2 * f3 * f4)
end

end # module ShellModelBitmask

# -----------------------------------------------------------------------------
# Tier 3: Thouless states exp(½ Σ_ij Z_ij c_i† c_j†)|0⟩, Pfaffians, HFB densities
# -----------------------------------------------------------------------------
module HeavyGrassmannian

using LinearAlgebra
export ThoulessState, pfaffian, thouless_overlap, thouless_overlap_squared,
       hfb_densities, generalized_density

struct ThoulessState{T<:Number}
    Z::Matrix{T}
    function ThoulessState(Z::AbstractMatrix{T}) where {T<:Number}
        size(Z, 1) == size(Z, 2) || throw(ArgumentError("Z must be square"))
        norm(Z + transpose(Z)) <= 1e-12 * max(1.0, norm(Z)) ||
            throw(ArgumentError("Z must be skew-symmetric (Zᵀ = -Z)"))
        new{T}(Matrix(Z))
    end
end

"""
    pfaffian(A)

Pfaffian of a skew-symmetric matrix by Parlett–Reid elimination with pivoting, O(n³),
sign included (Pf(A)² = det A).
"""
function pfaffian(A0::AbstractMatrix{T}) where {T<:Number}
    n = size(A0, 1)
    size(A0, 2) == n || throw(ArgumentError("square matrix required"))
    isodd(n) && return zero(float(T))
    A = Matrix{float(T)}(A0)
    pf = one(float(T))
    for k in 1:2:(n - 1)
        # pivot: largest |A[i, k]| for i > k
        kp = k + argmax(abs.(view(A, (k + 1):n, k)))
        if kp != k + 1
            A[[k + 1, kp], :] = A[[kp, k + 1], :]
            A[:, [k + 1, kp]] = A[:, [kp, k + 1]]
            pf = -pf
        end
        A[k + 1, k] == 0 && return zero(float(T))
        pf *= A[k, k + 1]
        if k + 2 <= n
            tau = A[k, (k + 2):n] ./ A[k, k + 1]
            # A[k+2:, k+2:] += tau * A[k+2:, k+1]ᵀ - A[k+2:, k+1] * tauᵀ
            col = A[(k + 2):n, k + 1]
            A[(k + 2):n, (k + 2):n] .+= tau * transpose(col) .- col * transpose(tau)
        end
    end
    return pf
end

"""
    thouless_overlap(s1, s2)

⟨Φ(Z₁)|Φ(Z₂)⟩ for unnormalized Thouless states, with its sign, via the Pfaffian
identity ⟨0|exp(½ c Z₁† c) exp(½ c† Z₂ c†)|0⟩ = (-1)^{M(M+1)/2} Pf([[Z₂, -I], [I, -Z̄₁]]).
"""
function thouless_overlap(s1::ThoulessState, s2::ThoulessState)
    M = size(s1.Z, 1)
    size(s2.Z, 1) == M || throw(DimensionMismatch("state sizes differ"))
    T = promote_type(eltype(s1.Z), eltype(s2.Z), Float64)
    B = zeros(T, 2M, 2M)
    B[1:M, 1:M] .= s2.Z
    B[1:M, (M + 1):2M] .= -Matrix{T}(I, M, M)
    B[(M + 1):2M, 1:M] .= Matrix{T}(I, M, M)
    B[(M + 1):2M, (M + 1):2M] .= -conj.(s1.Z)
    sgn = iseven(div(M * (M + 1), 2)) ? 1 : -1
    return sgn * pfaffian(B)
end

"Onishi: ⟨Φ(Z₁)|Φ(Z₂)⟩² = det(I + Z₁† Z₂) (sign-free)."
thouless_overlap_squared(s1::ThoulessState, s2::ThoulessState) =
    det(I + adjoint(s1.Z) * s2.Z)

"""
    hfb_densities(s) -> (ρ, κ)

Normalized densities of |Φ(Z)⟩ with ρ_ij = ⟨c_j† c_i⟩ and κ_ij = ⟨c_j c_i⟩:
ρ = Z (I + Z†Z)⁻¹ Z†,  κ = Z (I + Z†Z)⁻¹.
These closed forms are checked against brute-force Fock-space expectation values in
test_nuclear_grassmann.jl (M ≤ 6, real and complex Z).
"""
function hfb_densities(s::ThoulessState)
    Z = s.Z
    M = size(Z, 1)
    G = inv(I + adjoint(Z) * Z)           # (1 + Z†Z)⁻¹
    ρ = Z * G * adjoint(Z)
    κ = Z * G
    return (ρ, κ)
end

"Generalized density ℛ = [[ρ, κ], [-κ̄, I - ρ̄]] (the Lean `hfbDensity`)."
function generalized_density(ρ::AbstractMatrix, κ::AbstractMatrix)
    M = size(ρ, 1)
    return [ρ κ; -conj.(κ) (I(M) - conj.(ρ))]
end

end # module HeavyGrassmannian

end # module NuclearGrassmann

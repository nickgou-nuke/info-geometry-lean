# ozaki2_drazin_pinv.jl
# Stage 3 numerical engine:
#   1. Multi-slice Ozaki-II 15/16-modulus CRT GEMM with Garner mixed-radix reconstruction
#      (exact Int128 / BigInt CPU path + optional guarded CUDA path if explicitly enabled),
#      preserving full Float64 accuracy across mixed dynamic ranges (e.g. 1e8 vs 1e-8).
#   2. Factor-free Kato-Bruhat Drazin inverse regularization `drazin_regularize`
#      via Schur + Sylvester core-nilpotent splitting (A_core, A_nilp, A_D, index_k)
#      with nilpotent Jordan-cluster detection and explicit `abs_tol` alignment.
#
# Lean contracts:
#   - InfoGeometry.Canonical.OzakiIICRTExactness (gb10Moduli15, garnerReconstruct)
#   - InfoGeometry.Canonical.MoorePenroseDrazin (drazinCore_mul_drazinNilp_eq_zero,
#     drazinNilp_pow_succ_eq_zero, drazinInverse_mul_drazinNilp_eq_zero)

module Ozaki2DrazinPinv

using LinearAlgebra

export OZAKI2_MODULI_16,
       OZAKI2_MODULI_15,
       OZAKI2_MANT_SHIFT,
       garner_reconstruct,
       ozaki2_crt_gemm,
       ozaki2_crt_gemm_complex,
       drazin_regularize

# Exact 16-modulus and 15-modulus sets matching tools/fmd_proto/ozaki2_crt_engine.cuh
const OZAKI2_MODULI_16 = (
    256, 255, 253, 251, 247, 241, 239, 233,
    229, 227, 223, 211, 199, 197, 193, 191,
)
const OZAKI2_MODULI_15 = OZAKI2_MODULI_16[1:15]
const OZAKI2_MANT_SHIFT = 53

struct GarnerTable{T<:Integer}
    moduli::Vector{Int}
    Pprefix::Vector{T}
    invP::Vector{Int}
    Pmod::Matrix{Int}
    Mtotal::T
    Mhalf::T
end

function _build_garner_table(::Type{T}, moduli::AbstractVector{<:Integer}) where {T<:Integer}
    S = length(moduli)
    mods = Int.(collect(moduli))
    Pprefix = Vector{T}(undef, S)
    invP = Vector{Int}(undef, S)
    Pmod = zeros(Int, S, S)

    P = one(T)
    for r in 1:S
        Pprefix[r] = P
        mr = mods[r]
        if r == 1
            invP[r] = 1
        else
            p_mod = Int(mod(P, T(mr)))
            invP[r] = invmod(p_mod, mr)
        end
        for q in 1:(r - 1)
            Pmod[r, q] = Int(mod(Pprefix[q], T(mr)))
        end
        P *= T(mr)
    end
    return GarnerTable{T}(mods, Pprefix, invP, Pmod, P, P >> 1)
end

const _GARNER_15_U128 = _build_garner_table(UInt128, collect(OZAKI2_MODULI_15))
const _GARNER_16_U128 = _build_garner_table(UInt128, collect(OZAKI2_MODULI_16))
const _GARNER_15_BIG = _build_garner_table(BigInt, collect(OZAKI2_MODULI_15))
const _GARNER_16_BIG = _build_garner_table(BigInt, collect(OZAKI2_MODULI_16))

@inline function _sym_mod_float(val::Int64, m::Int)::Float64
    if m == 256
        r = Int(val & 255)
        return Float64(r > 128 ? r - 256 : r)
    end
    r = Int(mod(val, m))
    half = m >> 1
    return Float64(r > half ? r - m : r)
end

"""
    garner_reconstruct(residues, moduli=OZAKI2_MODULI_16; use_bigint=false)

Reconstructs a signed integer from its modular residues `residues[r] mod moduli[r]`
using Garner mixed-radix CRT reconstruction with symmetric centering in (-M/2, M/2].
"""
function garner_reconstruct(residues::AbstractVector{<:Integer},
                            moduli::AbstractVector{<:Integer}=collect(OZAKI2_MODULI_16);
                            use_bigint::Bool=false)
    S = length(moduli)
    length(residues) == S || throw(DimensionMismatch("Expected $S residues, got $(length(residues))"))
    tbl = if !use_bigint && S == 16 && Tuple(moduli) == OZAKI2_MODULI_16
        _GARNER_16_U128
    elseif !use_bigint && S == 15 && Tuple(moduli) == OZAKI2_MODULI_15
        _GARNER_15_U128
    elseif S == 16 && Tuple(moduli) == OZAKI2_MODULI_16
        _GARNER_16_BIG
    elseif S == 15 && Tuple(moduli) == OZAKI2_MODULI_15
        _GARNER_15_BIG
    else
        _build_garner_table(use_bigint ? BigInt : UInt128, moduli)
    end
    return _garner_scalar(residues, tbl)
end

function _garner_scalar(residues::AbstractVector{<:Integer}, tbl::GarnerTable{T}) where {T<:Integer}
    S = length(tbl.moduli)
    v = Vector{Int}(undef, S)
    x = zero(T)
    @inbounds for r in 1:S
        mr = tbl.moduli[r]
        cr = Int(mod(residues[r], mr))
        x_mod = 0
        for q in 1:(r - 1)
            x_mod += v[q] * tbl.Pmod[r, q]
        end
        xm = mod(x_mod, mr)
        diff = cr >= xm ? (cr - xm) : (cr + mr - xm)
        vr = mod(diff * tbl.invP[r], mr)
        v[r] = vr
        x += T(vr) * tbl.Pprefix[r]
    end
    if T === BigInt
        return x > tbl.Mhalf ? -(tbl.Mtotal - x) : x
    else
        if x > tbl.Mhalf
            return -Int128(tbl.Mtotal - x)
        else
            return Int128(x)
        end
    end
end

function _cuda_ozaki2_available()::Bool
    if !isdefined(Main, :CUDA)
        return false
    end
    try
        return Base.invokelatest(() -> Main.CUDA.functional())
    catch
        return false
    end
end

function _extract_row_slices(A::Matrix{Float64}, eff_shift::Int, max_slices::Int)
    M, K = size(A)
    rem = copy(A)
    slices = NamedTuple{(:q, :exp, :nz), Tuple{Matrix{Int64}, Vector{Int}, BitVector}}[]
    for _ in 1:max_slices
        expv = zeros(Int, M)
        nz = falses(M)
        q = zeros(Int64, M, K)
        any_nz = false
        @inbounds for i in 1:M
            mu = 0.0
            for k in 1:K
                av = abs(rem[i, k])
                av > mu && (mu = av)
            end
            if mu > 0.0
                any_nz = true
                _, e = frexp(mu)
                expv[i] = e
                nz[i] = true
                sc = eff_shift - e
                inv_sc = e - eff_shift
                for k in 1:K
                    rk = rem[i, k]
                    qk = round(Int64, ldexp(rk, sc))
                    q[i, k] = qk
                    if qk != 0
                        rem[i, k] = rk - ldexp(Float64(qk), inv_sc)
                    end
                end
            end
        end
        any_nz || break
        push!(slices, (q = q, exp = expv, nz = nz))
    end
    return slices
end

function _extract_col_slices(B::Matrix{Float64}, eff_shift::Int, max_slices::Int)
    K, N = size(B)
    rem = copy(B)
    slices = NamedTuple{(:q, :exp, :nz), Tuple{Matrix{Int64}, Vector{Int}, BitVector}}[]
    for _ in 1:max_slices
        expv = zeros(Int, N)
        nz = falses(N)
        q = zeros(Int64, K, N)
        any_nz = false
        @inbounds for j in 1:N
            mu = 0.0
            for k in 1:K
                av = abs(rem[k, j])
                av > mu && (mu = av)
            end
            if mu > 0.0
                any_nz = true
                _, e = frexp(mu)
                expv[j] = e
                nz[j] = true
                sc = eff_shift - e
                inv_sc = e - eff_shift
                for k in 1:K
                    rk = rem[k, j]
                    qk = round(Int64, ldexp(rk, sc))
                    q[k, j] = qk
                    if qk != 0
                        rem[k, j] = rk - ldexp(Float64(qk), inv_sc)
                    end
                end
            end
        end
        any_nz || break
        push!(slices, (q = q, exp = expv, nz = nz))
    end
    return slices
end

function _crt_accumulate_slice!(acc,
                                sA, sB,
                                tbl::GarnerTable,
                                eff_shift::Int,
                                use_bigint::Bool,
                                use_gpu::Bool,
                                use_bf_acc::Bool)
    M, K = size(sA.q)
    N = size(sB.q, 2)
    S = length(tbl.moduli)

    C_mod = Vector{Matrix{Float64}}(undef, S)
    Ar = Matrix{Float64}(undef, M, K)
    Br = Matrix{Float64}(undef, K, N)

    for r in 1:S
        mr = tbl.moduli[r]
        @inbounds for k in 1:K, i in 1:M
            Ar[i, k] = sA.nz[i] ? _sym_mod_float(sA.q[i, k], mr) : 0.0
        end
        @inbounds for j in 1:N, k in 1:K
            Br[k, j] = sB.nz[j] ? _sym_mod_float(sB.q[k, j], mr) : 0.0
        end
        if use_gpu
            C_mod[r] = Base.invokelatest(() -> begin
                dA = Main.CUDA.CuArray(Ar)
                dB = Main.CUDA.CuArray(Br)
                Array(dA * dB)
            end)
        else
            C_mod[r] = Ar * Br
        end
    end

    v = Vector{Int}(undef, S)
    @inbounds for j in 1:N
        sB.nz[j] || continue
        for i in 1:M
            sA.nz[i] || continue
            x = zero(eltype(tbl.Pprefix))
            for r in 1:S
                mr = tbl.moduli[r]
                raw = round(Int64, C_mod[r][i, j])
                cr = Int(mod(raw, mr))
                x_mod = 0
                for q in 1:(r - 1)
                    x_mod += v[q] * tbl.Pmod[r, q]
                end
                xm = mod(x_mod, mr)
                diff = cr >= xm ? (cr - xm) : (cr + mr - xm)
                vr = mod(diff * tbl.invP[r], mr)
                v[r] = vr
                x += eltype(tbl.Pprefix)(vr) * tbl.Pprefix[r]
            end
            shift = sA.exp[i] + sB.exp[j] - 2 * eff_shift
            if use_bigint
                sval = x > tbl.Mhalf ? -(tbl.Mtotal - x) : x
                if use_bf_acc
                    acc[i, j] += ldexp(BigFloat(sval), shift)
                else
                    acc[i, j] += ldexp(Float64(sval), shift)
                end
            else
                sval_128 = x > tbl.Mhalf ? -Int128(tbl.Mtotal - x) : Int128(x)
                if use_bf_acc
                    acc[i, j] += ldexp(BigFloat(sval_128), shift)
                else
                    acc[i, j] += ldexp(Float64(sval_128), shift)
                end
            end
        end
    end
end

"""
    ozaki2_crt_gemm(A, B; num_moduli=16, mant_shift=53, max_slices=6, use_bigint=false, use_cuda=false) -> Matrix{Float64}

Computes the matrix product `A * B` via multi-slice Ozaki-II 15/16-modulus CRT
splitting and Garner mixed-radix reconstruction. Adaptive mantissa slicing captures
arbitrary mixed dynamic ranges (e.g. `1e8` alongside `1e-8` in the same row/col)
to full `Float64` precision (`<= 1e-13`).
"""
function ozaki2_crt_gemm(A::AbstractMatrix{<:Real},
                         B::AbstractMatrix{<:Real};
                         num_moduli::Int=16,
                         mant_shift::Int=OZAKI2_MANT_SHIFT,
                         max_slices::Int=6,
                         use_bigint::Bool=false,
                         use_cuda::Bool=false)::Matrix{Float64}
    M, K = size(A)
    Kb, N = size(B)
    K == Kb || throw(DimensionMismatch("Cannot multiply $(size(A)) by $(size(B))"))
    (num_moduli == 15 || num_moduli == 16) ||
        throw(ArgumentError("num_moduli must be 15 or 16, got $num_moduli"))
    if M == 0 || N == 0 || K == 0
        return zeros(Float64, M, N)
    end

    # Ensure dynamic range fits inside (-M_total/2, M_total/2]:
    # |C_int| <= K * 2^(2 * s). For 15 moduli M_total/2 > 2^115; for 16 moduli > 2^123.
    max_bits = num_moduli == 16 ? 122 : 114
    k_bits = ceil(Int, log2(max(1, K)))
    eff_shift = min(mant_shift, (max_bits - k_bits) ÷ 2)
    eff_shift >= 40 || throw(ArgumentError("Inner dimension K=$K too large for CRT shift"))

    Af = Float64.(A)
    Bf = Float64.(B)
    slicesA = _extract_row_slices(Af, eff_shift, max_slices)
    slicesB = _extract_col_slices(Bf, eff_shift, max_slices)
    if isempty(slicesA) || isempty(slicesB)
        return zeros(Float64, M, N)
    end

    tbl = if use_bigint
        num_moduli == 16 ? _GARNER_16_BIG : _GARNER_15_BIG
    else
        num_moduli == 16 ? _GARNER_16_U128 : _GARNER_15_U128
    end
    use_gpu = use_cuda && _cuda_ozaki2_available()
    multi_slice = (length(slicesA) > 1 || length(slicesB) > 1)

    if multi_slice
        acc_bf = zeros(BigFloat, M, N)
        for sA in slicesA, sB in slicesB
            _crt_accumulate_slice!(acc_bf, sA, sB, tbl, eff_shift, use_bigint, use_gpu, true)
        end
        return Float64.(acc_bf)
    else
        acc_f = zeros(Float64, M, N)
        _crt_accumulate_slice!(acc_f, slicesA[1], slicesB[1], tbl, eff_shift, use_bigint, use_gpu, false)
        return acc_f
    end
end

"""
    ozaki2_crt_gemm_complex(A, B; kwargs...) -> Matrix{ComplexF64}

Complex GEMM via 4 exact real Ozaki-II CRT GEMMs:
  (Ar + i Ai)(Br + i Bi) = (Ar Br - Ai Bi) + i (Ar Bi + Ai Br).
"""
function ozaki2_crt_gemm_complex(A::AbstractMatrix{<:Number},
                                 B::AbstractMatrix{<:Number};
                                 kwargs...)::Matrix{ComplexF64}
    Ar = Float64.(real.(A))
    Ai = Float64.(imag.(A))
    Br = Float64.(real.(B))
    Bi = Float64.(imag.(B))
    Cr = ozaki2_crt_gemm(Ar, Br; kwargs...) .- ozaki2_crt_gemm(Ai, Bi; kwargs...)
    Ci = ozaki2_crt_gemm(Ar, Bi; kwargs...) .+ ozaki2_crt_gemm(Ai, Br; kwargs...)
    return complex.(Cr, Ci)
end

"""
    drazin_regularize(A; tol=1e-8, abs_tol=nothing)

Kato-Bruhat Drazin inverse regularization of any square matrix `A` without calling
singular-value factorization (using `opnorm(..., 1)` instead). Uses Schur decomposition
(`schur`, `ordschur`), nilpotent Jordan-cluster detection (handling perturbed `m x m`
nilpotent Jordan blocks whose eigenvalues split by O(eps^{1/m})), and Sylvester
block-diagonalization (`sylvester`) to construct:
  A = A_core + A_nilp,
  A_core * A_nilp = 0,  A_nilp * A_core = 0,
  A_D * A_nilp = 0,     A_nilp^index_k ≈ 0,   A^(index_k + 1) * A_D ≈ A^index_k.

If `abs_tol` is provided, uses `abs_tol` directly as the eigenvalue magnitude cutoff,
matching `ns_gcm_whiten`'s `eps_abs` threshold identically.
"""
function drazin_regularize(A::AbstractMatrix{T};
                           tol::Real=1e-8,
                           abs_tol::Union{Nothing, Real}=nothing) where {T<:Number}
    n, m = size(A)
    n == m || throw(DimensionMismatch("drazin_regularize requires a square matrix, got $(size(A))"))
    is_real_in = T <: Real
    if n == 0
        Z = zeros(is_real_in ? Float64 : ComplexF64, 0, 0)
        return (A_D=Z, A_core=Z, A_nilp=Z, index_k=0, P_core=Z, rank_core=0, n_singular=0)
    end

    Ac = ComplexF64.(A)
    normF = norm(Ac)
    norm1 = opnorm(Ac, 1)
    if normF == 0.0
        Z = zeros(is_real_in ? Float64 : ComplexF64, n, n)
        Ac_out = is_real_in ? Float64.(real.(Ac)) : Ac
        return (A_D=Z, A_core=Z, A_nilp=Ac_out, index_k=1, P_core=Z, rank_core=0, n_singular=n)
    end

    tol_eff = abs_tol === nothing ? Float64(tol) * max(1.0, norm1) : Float64(abs_tol)

    F = schur(Ac)
    eigs = diag(F.T)
    select = abs.(eigs) .> tol_eff

    # Nilpotent Jordan-cluster detection:
    # A perturbed m x m nilpotent Jordan block (m >= 2) has eigenvalues of magnitude
    # O(eps_mach^{1/m} * ||A||), while ||T_sub||_F >> max|lam(T_sub)| and
    # ||T_sub^m||_F / ||T_sub||_F^m <= 1e-9. Normal/diagonal small eigenvalues have
    # ||T_sub||_F <= sqrt(m) * max|lam| and are NEVER collapsed.
    if abs_tol === nothing
        s_scale = max(1.0, normF)
        max_jordan_r = max(tol_eff, 5e-3 * s_scale)
        best_select = select
        cand_radii = sort(unique(vcat([tol_eff],
            [abs(l) * (1.0 + 1e-6) for l in eigs if tol_eff < abs(l) <= max_jordan_r])))
        for rad in cand_radii
            sel_c = abs.(eigs) .> rad
            r_c = count(sel_c)
            m_c = n - r_c
            m_c >= 2 || continue
            Fo_c = r_c == 0 ? F : ordschur(F, sel_c)
            T_sub = @view Fo_c.T[(r_c + 1):n, (r_c + 1):n]
            nrm_sub = norm(T_sub)
            max_lam = maximum(abs, diag(T_sub))
            if nrm_sub > 10.0 * max(1e-15, max_lam)
                pow_sub = Matrix{ComplexF64}(T_sub)
                for _ in 2:m_c
                    pow_sub = pow_sub * T_sub
                end
                if norm(pow_sub) <= max(1e-12 * s_scale^m_c, 1e-9 * nrm_sub^m_c)
                    best_select = sel_c
                end
            end
        end
        select = best_select
    end

    r = count(select)

    if r == n
        P_core = Matrix{ComplexF64}(I, n, n)
        A_core = copy(Ac)
        A_nilp = zeros(ComplexF64, n, n)
        A_D = inv(Ac)
        return _format_drazin_result(A_D, A_core, A_nilp, 0, P_core, r, 0, is_real_in)
    elseif r == 0
        P_core = zeros(ComplexF64, n, n)
        A_core = zeros(ComplexF64, n, n)
        A_nilp = copy(Ac)
        A_D = zeros(ComplexF64, n, n)
        idx_k = _estimate_nilpotent_index(A_nilp, normF, n)
        return _format_drazin_result(A_D, A_core, A_nilp, idx_k, P_core, 0, n, is_real_in)
    end

    Fo = ordschur(F, select)
    Q = Fo.Z
    Tmat = Fo.T
    T11 = @view Tmat[1:r, 1:r]
    T12 = @view Tmat[1:r, (r + 1):n]
    T22 = @view Tmat[(r + 1):n, (r + 1):n]

    # T11 * X - X * T22 + T12 = 0  =>  S^{-1} T S = blkdiag(T11, T22)
    X = sylvester(Matrix(T11), -Matrix(T22), Matrix(T12))

    QS_1 = Q[:, 1:r]
    QS_2 = Q[:, 1:r] * X .+ Q[:, (r + 1):n]
    # Sinv * Q^H top r rows = Q_1^H - X * Q_2^H, bottom (n-r) rows = Q_2^H
    SinvQh_1 = adjoint(Q[:, 1:r]) .- X * adjoint(Q[:, (r + 1):n])
    SinvQh_2 = adjoint(Q[:, (r + 1):n])

    P_core = QS_1 * SinvQh_1
    A_core = QS_1 * (Matrix(T11) * SinvQh_1)
    A_nilp = QS_2 * (Matrix(T22) * SinvQh_2)
    T11_inv = inv(UpperTriangular(Matrix(T11)))
    A_D = QS_1 * (T11_inv * SinvQh_1)

    idx_k = _estimate_nilpotent_index(A_nilp, normF, n - r)
    return _format_drazin_result(A_D, A_core, A_nilp, idx_k, P_core, r, n - r, is_real_in)
end

function _estimate_nilpotent_index(A_nilp::Matrix{ComplexF64}, normA::Float64, max_k::Int)::Int
    thresh = 1e-12 * max(1.0, normA)
    if norm(A_nilp) <= thresh
        return 1
    end
    pow = copy(A_nilp)
    for k in 1:max(1, max_k)
        pow = pow * A_nilp # pow == A_nilp^(k + 1)
        if norm(pow) <= 1e-12 * max(1.0, normA^(k + 1)) || norm(pow) <= 1e-12
            return k + 1
        end
    end
    return max(1, max_k)
end

function _format_drazin_result(A_D, A_core, A_nilp, idx_k, P_core, r, n_sing, is_real_in::Bool)
    if is_real_in
        return (
            A_D = Float64.(real.(A_D)),
            A_core = Float64.(real.(A_core)),
            A_nilp = Float64.(real.(A_nilp)),
            index_k = idx_k,
            P_core = Float64.(real.(P_core)),
            rank_core = r,
            n_singular = n_sing,
        )
    else
        return (
            A_D = ComplexF64.(A_D),
            A_core = ComplexF64.(A_core),
            A_nilp = ComplexF64.(A_nilp),
            index_k = idx_k,
            P_core = ComplexF64.(P_core),
            rank_core = r,
            n_singular = n_sing,
        )
    end
end

end # module Ozaki2DrazinPinv

# SPDX-License-Identifier: Apache-2.0
"""
    OzakiDrazinIteration

Exact BigInt reference implementation of signed modular operand reduction,
Garner reconstruction, and finite Newton--Schulz/Cline iterations over integer
matrices. It also contains an exact rational reference for binary floating
input conversion to a fixed-point integer scale. The `Int8TensorCore` path
dispatches each modular product to the native cuBLAS INT8 Tensor Op backend;
fixed-point conversion remains a separate exact CPU operation.
"""
module OzakiDrazinIteration

using LinearAlgebra
using Libdl

export signed_symmetric_center, garner_reconstruct, ozaki_crt_gemm,
       Int8TensorCore, close!, ozaki_int8_tensor_gemm,
       ozaki_crt_gemm_tensorcore, ozaki_newton_schulz_step_tensorcore,
       ozaki_newton_schulz_iter_tensorcore, ozaki_cline_drazin_lift_tensorcore,
       ozaki_crt_gemm_2m_tensorcore, ozaki_newton_schulz_step_2m_tensorcore,
       ozaki_newton_schulz_iter_2m_tensorcore, ozaki_cline_drazin_lift_2m_tensorcore,
       ozaki_cline_drazin_error_residual_2m_tensorcore,
       ozaki_crt_gemm_2m,
       ozaki_newton_schulz_step, ozaki_newton_schulz_iter,
       ozaki_cline_drazin_lift, ozaki_newton_schulz_step_2m,
       ozaki_newton_schulz_iter_2m, ozaki_cline_drazin_lift_2m,
       ozaki_cline_drazin_error_residual_2m,
       fixedpoint_integer_matrix, ozaki_fixedpoint_gemm

function signed_symmetric_center(a::Integer, m::Integer)
    m > 0 || throw(DomainError(m, "modulus must be positive"))
    aa, mm = BigInt(a), BigInt(m)
    return aa - mm * fld(2aa + mm, 2mm)
end

function _check_moduli(moduli::AbstractVector{<:Integer})
    length(moduli) > 0 || throw(ArgumentError("at least one modulus is required"))
    ms = BigInt.(moduli)
    all(>(1), ms) || throw(ArgumentError("moduli must exceed one"))
    for i in eachindex(ms), j in firstindex(ms):i-1
        gcd(ms[i], ms[j]) == 1 || throw(ArgumentError("moduli must be pairwise coprime"))
    end
    return ms
end

"""Garner reconstruction to the unique representative in `[0, prod(moduli))`."""
function garner_reconstruct(residues::AbstractVector{<:Integer},
                            moduli::AbstractVector{<:Integer})
    length(residues) == length(moduli) ||
        throw(DimensionMismatch("residues and moduli must have equal length"))
    ms = _check_moduli(moduli)
    x, M = BigInt(0), BigInt(1)
    for (r, m) in zip(residues, ms)
        t = mod((BigInt(r) - x) * invmod(M, m), m)
        x += M * t
        M *= m
    end
    return x
end

function _big_matrix(A::AbstractMatrix{<:Integer})
    return BigInt.(A)
end

function _product_mod(A::Matrix{BigInt}, B::Matrix{BigInt}, m::BigInt)
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    Ap = map(x -> signed_symmetric_center(x, m), A)
    Bp = map(x -> signed_symmetric_center(x, m), B)
    return Ap * Bp
end

"""A loaded native cuBLAS backend for signed INT8 Tensor Op matrix products."""
mutable struct Int8TensorCore
    handle::Ptr{Cvoid}
    function Int8TensorCore(library_path::AbstractString)
        isfile(library_path) || throw(ArgumentError("CUDA library does not exist: $library_path"))
        handle = Libdl.dlopen(library_path)
        backend = new(handle)
        finalizer(close!, backend)
        return backend
    end
end

function close!(backend::Int8TensorCore)
    if backend.handle != C_NULL
        Libdl.dlclose(backend.handle)
        backend.handle = C_NULL
    end
    return nothing
end

"""
    ozaki_int8_tensor_gemm(backend, A, B)

Run one signed INT8 GEMM through `cublasGemmEx` with INT32 accumulation and
the Tensor Op algorithm. Matrices are column-major; the native backend pads
dimensions to multiples of four. The inner dimension must be below `2^17`,
which bounds every signed-residue dot product strictly inside INT32.
"""
function ozaki_int8_tensor_gemm(backend::Int8TensorCore,
                                A::AbstractMatrix{Int8}, B::AbstractMatrix{Int8})
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    k = size(A, 2)
    k < 2^17 || throw(DomainError(k, "INT8 dot products must have inner dimension below 2^17"))
    dims = (size(A, 1), size(B, 2), k)
    all(d -> d <= typemax(Cint), dims) || throw(OverflowError("matrix dimensions exceed the cuBLAS C ABI"))
    backend.handle != C_NULL || throw(ArgumentError("the cuBLAS backend is closed"))
    Ac, Bc = Matrix{Int8}(A), Matrix{Int8}(B)
    C = zeros(Int32, size(A, 1), size(B, 2))
    entry = Libdl.dlsym(backend.handle, :ozaki_int8_gemm_tensor_op)
    status = ccall(entry, Cint,
                   (Cint, Cint, Cint, Ptr{Int8}, Ptr{Int8}, Ptr{Int32}),
                   size(A, 1), size(B, 2), k, Ac, Bc, C)
    status == 0 || throw(ErrorException("cuBLAS INT8 Tensor Op GEMM failed with backend status $status"))
    return C
end

function _tensorcore_product_mod(backend::Int8TensorCore,
                                 A::Matrix{BigInt}, B::Matrix{BigInt}, m::BigInt)
    m <= 256 || throw(DomainError(m, "signed INT8 CRT moduli must not exceed 256"))
    Ap = map(x -> Int8(signed_symmetric_center(x, m)), A)
    Bp = map(x -> Int8(signed_symmetric_center(x, m)), B)
    return ozaki_int8_tensor_gemm(backend, Ap, Bp)
end

"""
    ozaki_crt_gemm_tensorcore(A, B, moduli, backend)

Compute `A*B` with one cuBLAS signed INT8 Tensor Op GEMM per modulus, then
perform exact Garner reconstruction on the host. The inexpensive bound
`K*maxabs(A)*maxabs(B)` must lie strictly below half the CRT modulus; this
guarantees both centered recovery and that the CPU never needs to form `A*B`
as a validation oracle. Every modular GEMM also enforces `K < 2^17`.
"""
function ozaki_crt_gemm_tensorcore(A::AbstractMatrix{<:Integer},
                                  B::AbstractMatrix{<:Integer},
                                  moduli::AbstractVector{<:Integer},
                                  backend::Int8TensorCore)
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    ms = _check_moduli(moduli)
    A0, B0 = BigInt.(A), BigInt.(B)
    M = prod(ms)
    amax = maximum(abs, A0; init=BigInt(0))
    bmax = maximum(abs, B0; init=BigInt(0))
    bound = BigInt(size(A, 2)) * amax * bmax
    2bound < M || throw(DomainError(bound, "entrywise product bound must be strictly below half the CRT modulus"))

    partial = [_tensorcore_product_mod(backend, A0, B0, m) for m in ms]
    result = Matrix{BigInt}(undef, size(A, 1), size(B, 2))
    for i in axes(result, 1), j in axes(result, 2)
        residues = [mod(BigInt(partial[t][i, j]), ms[t]) for t in eachindex(ms)]
        y = garner_reconstruct(residues, ms)
        result[i, j] = 2y < M ? y : y - M
    end
    return result
end

"""
    ozaki_crt_gemm_2m_tensorcore(Are, Aim, Bre, Bim, moduli, roots, backend)

Exact complex integer GEMM via the two-product identity in each odd residue
ring. Each of the two modular products is dispatched to signed INT8 Tensor
Ops; Garner reconstruction recovers real and imaginary parts under separate
entrywise product bounds.
"""
function ozaki_crt_gemm_2m_tensorcore(Are::AbstractMatrix{<:Integer},
                                     Aim::AbstractMatrix{<:Integer},
                                     Bre::AbstractMatrix{<:Integer},
                                     Bim::AbstractMatrix{<:Integer},
                                     moduli::AbstractVector{<:Integer},
                                     roots::AbstractVector{<:Integer},
                                     backend::Int8TensorCore)
    size(Are) == size(Aim) || throw(DimensionMismatch("real and imaginary parts of A must match"))
    size(Bre) == size(Bim) || throw(DimensionMismatch("real and imaginary parts of B must match"))
    size(Are, 2) == size(Bre, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    ms = _check_moduli(moduli)
    length(ms) == length(roots) || throw(DimensionMismatch("one square root is required per modulus"))
    ss = BigInt.(roots)
    for (m, s) in zip(ms, ss)
        isodd(m) || throw(ArgumentError("two-product complex reconstruction requires odd moduli"))
        m <= 256 || throw(DomainError(m, "signed INT8 CRT moduli must not exceed 256"))
        mod(s * s, m) == m - 1 || throw(ArgumentError("each root must satisfy s^2 = -1 modulo its modulus"))
    end

    Ar, Ai, Br, Bi = BigInt.(Are), BigInt.(Aim), BigInt.(Bre), BigInt.(Bim)
    k = BigInt(size(Are, 2))
    re_bound = k * (maximum(abs, Ar; init=BigInt(0)) * maximum(abs, Br; init=BigInt(0)) +
                    maximum(abs, Ai; init=BigInt(0)) * maximum(abs, Bi; init=BigInt(0)))
    im_bound = k * (maximum(abs, Ar; init=BigInt(0)) * maximum(abs, Bi; init=BigInt(0)) +
                    maximum(abs, Ai; init=BigInt(0)) * maximum(abs, Br; init=BigInt(0)))
    M = prod(ms)
    2re_bound < M && 2im_bound < M ||
        throw(DomainError((re_bound, im_bound), "real and imaginary product bounds must be below half the CRT modulus"))

    residues_re = Vector{Matrix{BigInt}}(undef, length(ms))
    residues_im = Vector{Matrix{BigInt}}(undef, length(ms))
    for t in eachindex(ms)
        m, s = ms[t], ss[t]
        Ap = map((x, y) -> Int8(signed_symmetric_center(x + s * y, m)), Ar, Ai)
        Am = map((x, y) -> Int8(signed_symmetric_center(x - s * y, m)), Ar, Ai)
        Bp = map((x, y) -> Int8(signed_symmetric_center(x + s * y, m)), Br, Bi)
        Bm = map((x, y) -> Int8(signed_symmetric_center(x - s * y, m)), Br, Bi)
        Cplus = BigInt.(ozaki_int8_tensor_gemm(backend, Ap, Bp))
        Cminus = BigInt.(ozaki_int8_tensor_gemm(backend, Am, Bm))
        inv_two = invmod(BigInt(2), m)
        residues_re[t] = mod.(inv_two .* (Cplus .+ Cminus), m)
        residues_im[t] = mod.(inv_two * s .* (Cminus .- Cplus), m)
    end

    out_re = Matrix{BigInt}(undef, size(Are, 1), size(Bre, 2))
    out_im = similar(out_re)
    for i in axes(out_re, 1), j in axes(out_re, 2)
        rr = [residues_re[t][i, j] for t in eachindex(ms)]
        ri = [residues_im[t][i, j] for t in eachindex(ms)]
        out_re[i, j] = _centered_crt_entry(rr, ms)
        out_im[i, j] = _centered_crt_entry(ri, ms)
    end
    return out_re, out_im
end

"One exact CRT-routed Newton--Schulz step with each residue GEMM on cuBLAS Tensor Ops."
function ozaki_newton_schulz_step_tensorcore(A::AbstractMatrix{<:Integer},
                                             X::AbstractMatrix{<:Integer},
                                             moduli::AbstractVector{<:Integer},
                                             backend::Int8TensorCore)
    AX = ozaki_crt_gemm_tensorcore(A, X, moduli, backend)
    size(A, 1) == size(A, 2) || throw(DimensionMismatch("A must be square"))
    Y = 2 .* Matrix{BigInt}(I, size(A, 1), size(A, 1)) .- AX
    return ozaki_crt_gemm_tensorcore(X, Y, moduli, backend)
end

"Run a fixed number of checked Newton--Schulz updates through INT8 Tensor Ops."
function ozaki_newton_schulz_iter_tensorcore(A::AbstractMatrix{<:Integer},
                                             X0::AbstractMatrix{<:Integer}, steps::Integer,
                                             moduli::AbstractVector{<:Integer},
                                             backend::Int8TensorCore)
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    X = BigInt.(X0)
    for _ in 1:steps
        X = ozaki_newton_schulz_step_tensorcore(A, X, moduli, backend)
    end
    return X
end

"One complex Newton--Schulz step with both modular GEMMs dispatched to INT8 Tensor Ops."
function ozaki_newton_schulz_step_2m_tensorcore(
        Are::AbstractMatrix{<:Integer}, Aim::AbstractMatrix{<:Integer},
        Xre::AbstractMatrix{<:Integer}, Xim::AbstractMatrix{<:Integer},
        moduli::AbstractVector{<:Integer}, roots::AbstractVector{<:Integer},
        backend::Int8TensorCore)
    AXre, AXim = ozaki_crt_gemm_2m_tensorcore(Are, Aim, Xre, Xim, moduli, roots, backend)
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    Yre = 2 .* Matrix{BigInt}(I, size(Are, 1), size(Are, 1)) .- AXre
    Yim = -AXim
    return ozaki_crt_gemm_2m_tensorcore(Xre, Xim, Yre, Yim, moduli, roots, backend)
end

"Run a fixed number of complex Newton--Schulz updates through INT8 Tensor Ops."
function ozaki_newton_schulz_iter_2m_tensorcore(
        Are::AbstractMatrix{<:Integer}, Aim::AbstractMatrix{<:Integer},
        Xre::AbstractMatrix{<:Integer}, Xim::AbstractMatrix{<:Integer}, steps::Integer,
        moduli::AbstractVector{<:Integer}, roots::AbstractVector{<:Integer},
        backend::Int8TensorCore)
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    Xr, Xi = BigInt.(Xre), BigInt.(Xim)
    for _ in 1:steps
        Xr, Xi = ozaki_newton_schulz_step_2m_tensorcore(
            Are, Aim, Xr, Xi, moduli, roots, backend)
    end
    return Xr, Xi
end

function _tensorcore_power(A::Matrix{BigInt}, exponent::Integer,
                           moduli::AbstractVector{<:Integer}, backend::Int8TensorCore)
    exponent >= 0 || throw(DomainError(exponent, "matrix power must be nonnegative"))
    size(A, 1) == size(A, 2) || throw(DimensionMismatch("A must be square"))
    P = Matrix{BigInt}(I, size(A, 1), size(A, 1))
    B = copy(A)
    e = BigInt(exponent)
    while e > 0
        if isodd(e)
            P = ozaki_crt_gemm_tensorcore(P, B, moduli, backend)
        end
        e = div(e, 2)
        if e > 0
            B = ozaki_crt_gemm_tensorcore(B, B, moduli, backend)
        end
    end
    return P
end

"""
    ozaki_cline_drazin_lift_tensorcore(A, G, index, steps, moduli, backend)

Evaluate the finite Cline lift `A^k * NS(A^(2k+1), G, steps) * A^k`; every
matrix product in the powers, Newton--Schulz recurrence, and outer lift is
dispatched to the cuBLAS INT8 Tensor Op backend, with a strict CRT recovery
bound checked before each product.
"""
function ozaki_cline_drazin_lift_tensorcore(A::AbstractMatrix{<:Integer},
                                            G::AbstractMatrix{<:Integer},
                                            index::Integer, steps::Integer,
                                            moduli::AbstractVector{<:Integer},
                                            backend::Int8TensorCore)
    index >= 0 || throw(DomainError(index, "index must be nonnegative"))
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    A0 = BigInt.(A)
    size(A0, 1) == size(A0, 2) || throw(DimensionMismatch("A must be square"))
    size(G) == size(A0) || throw(DimensionMismatch("seed must match A"))
    k = Int(index)
    B = _tensorcore_power(A0, 2k + 1, moduli, backend)
    X = ozaki_newton_schulz_iter_tensorcore(B, G, steps, moduli, backend)
    Ak = _tensorcore_power(A0, k, moduli, backend)
    left = ozaki_crt_gemm_tensorcore(Ak, X, moduli, backend)
    return ozaki_crt_gemm_tensorcore(left, Ak, moduli, backend)
end

function _tensorcore_power_2m(Are::Matrix{BigInt}, Aim::Matrix{BigInt}, exponent::Integer,
                              moduli::AbstractVector{<:Integer}, roots::AbstractVector{<:Integer},
                              backend::Int8TensorCore)
    exponent >= 0 || throw(DomainError(exponent, "matrix power must be nonnegative"))
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    size(Aim) == size(Are) || throw(DimensionMismatch("real and imaginary parts of A must match"))
    Pr = Matrix{BigInt}(I, size(Are, 1), size(Are, 1))
    Pi = zeros(BigInt, size(Are))
    Br, Bi = copy(Are), copy(Aim)
    e = BigInt(exponent)
    while e > 0
        if isodd(e)
            Pr, Pi = ozaki_crt_gemm_2m_tensorcore(
                Pr, Pi, Br, Bi, moduli, roots, backend)
        end
        e = div(e, 2)
        if e > 0
            Br, Bi = ozaki_crt_gemm_2m_tensorcore(
                Br, Bi, Br, Bi, moduli, roots, backend)
        end
    end
    return Pr, Pi
end

"""
    ozaki_cline_drazin_lift_2m_tensorcore(Are, Aim, Gre, Gim, index, steps,
                                         moduli, roots, backend)

Evaluate the finite complex Cline lift with the two-product modular identity;
all power, Newton--Schulz, and outer products run through the cuBLAS INT8
Tensor Op backend.
"""
function ozaki_cline_drazin_lift_2m_tensorcore(
        Are::AbstractMatrix{<:Integer}, Aim::AbstractMatrix{<:Integer},
        Gre::AbstractMatrix{<:Integer}, Gim::AbstractMatrix{<:Integer},
        index::Integer, steps::Integer, moduli::AbstractVector{<:Integer},
        roots::AbstractVector{<:Integer}, backend::Int8TensorCore)
    index >= 0 || throw(DomainError(index, "index must be nonnegative"))
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    size(Aim) == size(Are) || throw(DimensionMismatch("real and imaginary parts of A must match"))
    size(Gre) == size(Are) == size(Gim) || throw(DimensionMismatch("seed components must match A"))
    Ar, Ai = BigInt.(Are), BigInt.(Aim)
    k = Int(index)
    Br, Bi = _tensorcore_power_2m(Ar, Ai, 2k + 1, moduli, roots, backend)
    Xr, Xi = ozaki_newton_schulz_iter_2m_tensorcore(
        Br, Bi, Gre, Gim, steps, moduli, roots, backend)
    Akr, Aki = _tensorcore_power_2m(Ar, Ai, k, moduli, roots, backend)
    Lr, Li = ozaki_crt_gemm_2m_tensorcore(Akr, Aki, Xr, Xi, moduli, roots, backend)
    return ozaki_crt_gemm_2m_tensorcore(Lr, Li, Akr, Aki, moduli, roots, backend)
end

"""
    ozaki_cline_drazin_error_residual_2m_tensorcore(
        Are, Aim, Dre, Dim, Gre, Gim, index, steps, moduli, roots, backend)

Compute the finite Cline--Newton--Schulz error residual using the same 2M CRT
Tensor Op path as the iterate. For a Drazin inverse `D` of index `k`, the
returned Gaussian-integer matrix pair equals the finite Cline lift minus `D`,
provided each centered CRT reconstruction is unaliased. The routine computes
the residual expression directly; it does not assume that the Newton--Schulz
seed is an exact inverse or assert convergence as `steps` grows.
"""
function ozaki_cline_drazin_error_residual_2m_tensorcore(
        Are::AbstractMatrix{<:Integer}, Aim::AbstractMatrix{<:Integer},
        Dre::AbstractMatrix{<:Integer}, Dim::AbstractMatrix{<:Integer},
        Gre::AbstractMatrix{<:Integer}, Gim::AbstractMatrix{<:Integer},
        index::Integer, steps::Integer, moduli::AbstractVector{<:Integer},
        roots::AbstractVector{<:Integer}, backend::Int8TensorCore)
    index >= 0 || throw(DomainError(index, "index must be nonnegative"))
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    size(Aim) == size(Are) || throw(DimensionMismatch("real and imaginary parts of A must match"))
    size(Dre) == size(Are) == size(Dim) || throw(DimensionMismatch("D components must match A"))
    size(Gre) == size(Are) == size(Gim) || throw(DimensionMismatch("seed components must match A"))

    Ar, Ai = BigInt.(Are), BigInt.(Aim)
    k = Int(index)
    Br, Bi = _tensorcore_power_2m(Ar, Ai, 2k + 1, moduli, roots, backend)
    BGr, BGi = ozaki_crt_gemm_2m_tensorcore(
        Br, Bi, Gre, Gim, moduli, roots, backend)
    Ire = Matrix{BigInt}(I, size(Are, 1), size(Are, 1))
    Iim = zeros(BigInt, size(Are))
    Rr, Ri = Ire .- BGr, Iim .- BGi
    Rp, Ip = _tensorcore_power_2m(Rr, Ri, big(2)^Int(steps), moduli, roots, backend)
    RB_r, RB_i = ozaki_crt_gemm_2m_tensorcore(Rp, Ip, Br, Bi, moduli, roots, backend)
    Dp_r, Dp_i = _tensorcore_power_2m(
        BigInt.(Dre), BigInt.(Dim), k + 1, moduli, roots, backend)
    left_r, left_i = ozaki_crt_gemm_2m_tensorcore(
        Dp_r, Dp_i, .-RB_r, .-RB_i, moduli, roots, backend)
    return ozaki_crt_gemm_2m_tensorcore(
        left_r, left_i, Dp_r, Dp_i, moduli, roots, backend)
end

"""
    ozaki_crt_gemm(A, B, moduli; require_centered_bound=true)

Compute an integer matrix product by reducing operands to signed symmetric
residues modulo each pairwise-coprime modulus, multiplying each residue pair,
then reconstructing each output entry by Garner CRT. Exact recovery requires
`2abs((A*B)[i,j]) < prod(moduli)` for every entry; this strict condition is
checked by default.
"""
function ozaki_crt_gemm(A::AbstractMatrix{<:Integer}, B::AbstractMatrix{<:Integer},
                        moduli::AbstractVector{<:Integer};
                        require_centered_bound::Bool=true)
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    ms = _check_moduli(moduli)
    A0, B0 = _big_matrix(A), _big_matrix(B)
    exact = A0 * B0
    M = prod(ms)
    if require_centered_bound && any(x -> 2abs(x) >= M, exact)
        throw(DomainError(M, "product entries do not satisfy the strict centered CRT bound"))
    end
    partial = [_product_mod(A0, B0, m) for m in ms]
    result = similar(exact)
    for i in axes(exact, 1), j in axes(exact, 2)
        residues = [mod(partial[t][i, j], ms[t]) for t in eachindex(ms)]
        y = garner_reconstruct(residues, ms)
        result[i, j] = 2y <= M ? y : y - M
    end
    return result
end

function _centered_crt_entry(residues::AbstractVector{<:Integer}, moduli::Vector{BigInt})
    M = prod(moduli)
    y = garner_reconstruct(residues, moduli)
    return 2y <= M ? y : y - M
end

"""
    ozaki_crt_gemm_2m(Areal, Aimag, Breal, Bimag, moduli, roots)

Compute the exact complex integer matrix product using the two-product modular
identity at each modulus. Each odd modulus `m` must be supplied with a root
`s` satisfying `s^2 = -1 mod m`; reconstruction uses the invertible residue
`2⁻¹ mod m`. The two modular products encode `Re(A*B)` and `Im(A*B)`, which are
reconstructed independently by Garner CRT. Exact signed recovery requires the
strict centered CRT bound for every real and imaginary output entry.

This is a BigInt reference implementation. It does not quantize floating-point
inputs, call cuBLAS, launch a GPU kernel, or certify device rounding.
"""
function ozaki_crt_gemm_2m(Areal::AbstractMatrix{<:Integer},
                           Aimag::AbstractMatrix{<:Integer},
                           Breal::AbstractMatrix{<:Integer},
                           Bimag::AbstractMatrix{<:Integer},
                           moduli::AbstractVector{<:Integer},
                           roots::AbstractVector{<:Integer};
                           require_centered_bound::Bool=true)
    size(Areal) == size(Aimag) || throw(DimensionMismatch("real and imaginary A parts must match"))
    size(Breal) == size(Bimag) || throw(DimensionMismatch("real and imaginary B parts must match"))
    size(Areal, 2) == size(Breal, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    length(moduli) == length(roots) || throw(DimensionMismatch("one square root is required per modulus"))
    ms = _check_moduli(moduli)
    ss = BigInt.(roots)
    for (m, s) in zip(ms, ss)
        isodd(m) || throw(ArgumentError("2M reconstruction requires odd moduli"))
        mod(s * s, m) == m - 1 || throw(ArgumentError("each root must satisfy s^2 = -1 modulo m"))
    end

    Ar, Ai, Br, Bi = BigInt.(Areal), BigInt.(Aimag), BigInt.(Breal), BigInt.(Bimag)
    exact_re = Ar * Br - Ai * Bi
    exact_im = Ar * Bi + Ai * Br
    M = prod(ms)
    if require_centered_bound &&
       (any(x -> 2abs(x) >= M, exact_re) || any(x -> 2abs(x) >= M, exact_im))
        throw(DomainError(M, "real and imaginary products must satisfy the strict centered CRT bound"))
    end

    residues_re = [similar(exact_re) for _ in eachindex(ms)]
    residues_im = [similar(exact_im) for _ in eachindex(ms)]
    for t in eachindex(ms)
        m, s = ms[t], ss[t]
        inv_two = invmod(BigInt(2), m)
        plus_A = mod.(Ar .+ s .* Ai, m)
        minus_A = mod.(Ar .- s .* Ai, m)
        plus_B = mod.(Br .+ s .* Bi, m)
        minus_B = mod.(Br .- s .* Bi, m)
        Cplus = mod.(plus_A * plus_B, m)
        Cminus = mod.(minus_A * minus_B, m)
        residues_re[t] .= mod.(inv_two .* (Cplus .+ Cminus), m)
        residues_im[t] .= mod.(inv_two * s .* (Cminus .- Cplus), m)
    end

    out_re, out_im = similar(exact_re), similar(exact_im)
    for i in axes(exact_re, 1), j in axes(exact_re, 2)
        rr = [residues_re[t][i, j] for t in eachindex(ms)]
        ri = [residues_im[t][i, j] for t in eachindex(ms)]
        out_re[i, j] = _centered_crt_entry(rr, ms)
        out_im[i, j] = _centered_crt_entry(ri, ms)
    end
    return out_re, out_im
end

"""
    fixedpoint_integer_matrix(A, bits)

Convert each finite binary floating-point entry to its exact rational value,
then floor `2^bits * x` using integer division. This models the stated
fixed-point input conversion exactly; it does not use floating arithmetic in
the quantizer and does not emulate a device conversion instruction.
"""
function fixedpoint_integer_matrix(A::AbstractMatrix{<:AbstractFloat}, bits::Integer)
    bits >= 0 || throw(DomainError(bits, "fixed-point bit count must be nonnegative"))
    all(isfinite, A) || throw(ArgumentError("fixed-point input must be finite"))
    scale = BigInt(1) << bits
    return map(A) do x
        r = Rational{BigInt}(x)
        fld(numerator(r) * scale, denominator(r))
    end
end

"""
    ozaki_fixedpoint_gemm(A, B, moduli, bits)

Exactly floor-quantize two finite floating-point matrices at the common
`2^bits` scale, multiply the integer matrices with the checked CRT routine,
and return the represented product as exact rationals together with the
entrywise forward-error bound
`K * (δ * maxabs(B) + (maxabs(A) + δ) * δ)`, `δ = 2^-bits`.

This is an exact CPU reference calculation for the mathematical conversion +
integer-CRT pipeline. It is not a cuBLAS or Tensor Core backend.
"""
function ozaki_fixedpoint_gemm(A::AbstractMatrix{<:AbstractFloat},
                               B::AbstractMatrix{<:AbstractFloat},
                               moduli::AbstractVector{<:Integer}, bits::Integer)
    size(A, 2) == size(B, 1) || throw(DimensionMismatch("matrix product dimensions mismatch"))
    Ai = fixedpoint_integer_matrix(A, bits)
    Bi = fixedpoint_integer_matrix(B, bits)
    Cint = ozaki_crt_gemm(Ai, Bi, moduli)
    scale = BigInt(1) << bits
    represented = map(x -> x // (scale * scale), Cint)

    Ar = map(Rational{BigInt}, A)
    Br = map(Rational{BigInt}, B)
    amax = maximum(abs, Ar; init=BigInt(0) // BigInt(1))
    bmax = maximum(abs, Br; init=BigInt(0) // BigInt(1))
    δ = BigInt(1) // scale
    bound = size(A, 2) * (δ * bmax + (amax + δ) * δ)
    return (value=represented, integer_product=Cint, error_bound=bound,
            input_scale=scale)
end

"""One complex Newton--Schulz step, with each matrix product evaluated by 2M CRT."""
function ozaki_newton_schulz_step_2m(Are::AbstractMatrix{<:Integer},
                                     Aim::AbstractMatrix{<:Integer},
                                     Xre::AbstractMatrix{<:Integer},
                                     Xim::AbstractMatrix{<:Integer},
                                     moduli::AbstractVector{<:Integer},
                                     roots::AbstractVector{<:Integer})
    AXre, AXim = ozaki_crt_gemm_2m(Are, Aim, Xre, Xim, moduli, roots)
    Yre = 2 .* Matrix{BigInt}(I, size(Are, 1), size(Are, 1)) .- AXre
    Yim = -AXim
    return ozaki_crt_gemm_2m(Xre, Xim, Yre, Yim, moduli, roots)
end

"""Run a fixed number of complex Newton--Schulz steps through 2M CRT GEMMs."""
function ozaki_newton_schulz_iter_2m(Are::AbstractMatrix{<:Integer},
                                     Aim::AbstractMatrix{<:Integer},
                                     Xre::AbstractMatrix{<:Integer},
                                     Xim::AbstractMatrix{<:Integer}, steps::Integer,
                                     moduli::AbstractVector{<:Integer},
                                     roots::AbstractVector{<:Integer})
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    Xr, Xi = BigInt.(Xre), BigInt.(Xim)
    for _ in 1:steps
        Xr, Xi = ozaki_newton_schulz_step_2m(Are, Aim, Xr, Xi, moduli, roots)
    end
    return Xr, Xi
end

function _twoM_power_2m(Are::AbstractMatrix{<:Integer}, Aim::AbstractMatrix{<:Integer},
                        exponent::Integer, moduli::AbstractVector{<:Integer},
                        roots::AbstractVector{<:Integer})
    exponent >= 0 || throw(DomainError(exponent, "matrix power must be nonnegative"))
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    size(Aim) == size(Are) || throw(DimensionMismatch("real and imaginary A parts must match"))
    Pr = Matrix{BigInt}(I, size(Are, 1), size(Are, 1))
    Pi = zeros(BigInt, size(Are))
    Br, Bi = BigInt.(Are), BigInt.(Aim)
    e = BigInt(exponent)
    while e > 0
        if isodd(e)
            Pr, Pi = ozaki_crt_gemm_2m(Pr, Pi, Br, Bi, moduli, roots)
        end
        e = div(e, 2)
        if e > 0
            Br, Bi = ozaki_crt_gemm_2m(Br, Bi, Br, Bi, moduli, roots)
        end
    end
    return Pr, Pi
end

"""
    ozaki_cline_drazin_lift_2m(Are, Aim, Gre, Gim, index, steps, moduli, roots)

Evaluate the finite complex Cline lift `A^k * NS(A^(2k+1),G,steps) * A^k`.
Every product in the powers, Newton--Schulz iteration, and outer lift uses the
2M modular GEMM routine. This remains an exact BigInt CPU computation subject
to the supplied centered CRT bounds, not Tensor Core dispatch.
"""
function ozaki_cline_drazin_lift_2m(Are::AbstractMatrix{<:Integer},
                                   Aim::AbstractMatrix{<:Integer},
                                   Gre::AbstractMatrix{<:Integer},
                                   Gim::AbstractMatrix{<:Integer}, index::Integer,
                                   steps::Integer, moduli::AbstractVector{<:Integer},
                                   roots::AbstractVector{<:Integer})
    index >= 0 || throw(DomainError(index, "index must be nonnegative"))
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    size(Aim) == size(Are) || throw(DimensionMismatch("real and imaginary A parts must match"))
    size(Gre) == size(Are) == size(Gim) || throw(DimensionMismatch("seed must match A"))
    k = Int(index)
    B_re, B_im = _twoM_power_2m(Are, Aim, 2k + 1, moduli, roots)
    X_re, X_im = ozaki_newton_schulz_iter_2m(B_re, B_im, Gre, Gim,
                                             steps, moduli, roots)
    A_k_re, A_k_im = _twoM_power_2m(Are, Aim, k, moduli, roots)
    L_re, L_im = ozaki_crt_gemm_2m(A_k_re, A_k_im, X_re, X_im, moduli, roots)
    return ozaki_crt_gemm_2m(L_re, L_im, A_k_re, A_k_im, moduli, roots)
end

"""
    ozaki_cline_drazin_error_residual_2m(Are, Aim, Dre, Dim, Gre, Gim,
                                         index, steps, moduli, roots)

Evaluate the exact finite Cline--Newton--Schulz residual
`D^(k+1) * (-(I - A^(2k+1)G)^(2^steps) * A^(2k+1)) * D^(k+1)`
using 2M CRT GEMMs for every matrix product. For a Drazin inverse `D`, this
equals `ozaki_cline_drazin_lift_2m(...) - D` over the Gaussian integers,
including when `G` is an approximate seed. Inputs are integer component
matrices; CRT centered bounds must hold at every intermediate product. This is
an exact CPU reference calculation, not a norm estimate, convergence proof,
or Tensor Core launch.
"""
function ozaki_cline_drazin_error_residual_2m(
        Are::AbstractMatrix{<:Integer}, Aim::AbstractMatrix{<:Integer},
        Dre::AbstractMatrix{<:Integer}, Dim::AbstractMatrix{<:Integer},
        Gre::AbstractMatrix{<:Integer}, Gim::AbstractMatrix{<:Integer},
        index::Integer, steps::Integer, moduli::AbstractVector{<:Integer},
        roots::AbstractVector{<:Integer})
    index >= 0 || throw(DomainError(index, "index must be nonnegative"))
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    size(Are, 1) == size(Are, 2) || throw(DimensionMismatch("A must be square"))
    size(Aim) == size(Are) || throw(DimensionMismatch("real and imaginary A parts must match"))
    size(Dre) == size(Are) == size(Dim) || throw(DimensionMismatch("D must match A"))
    size(Gre) == size(Are) == size(Gim) || throw(DimensionMismatch("seed must match A"))

    k = Int(index)
    B_re, B_im = _twoM_power_2m(Are, Aim, 2k + 1, moduli, roots)
    BG_re, BG_im = ozaki_crt_gemm_2m(B_re, B_im, Gre, Gim, moduli, roots)
    I_re = Matrix{BigInt}(I, size(Are, 1), size(Are, 1))
    I_im = zeros(BigInt, size(Are))
    residual_re, residual_im = I_re .- BG_re, I_im .- BG_im
    pow_re, pow_im = _twoM_power_2m(residual_re, residual_im, 2^Int(steps), moduli, roots)
    powB_re, powB_im = ozaki_crt_gemm_2m(pow_re, pow_im, B_re, B_im, moduli, roots)
    negpowB_re, negpowB_im = .-powB_re, .-powB_im
    Dpow_re, Dpow_im = _twoM_power_2m(Dre, Dim, k + 1, moduli, roots)
    left_re, left_im = ozaki_crt_gemm_2m(Dpow_re, Dpow_im,
                                         negpowB_re, negpowB_im, moduli, roots)
    return ozaki_crt_gemm_2m(left_re, left_im, Dpow_re, Dpow_im, moduli, roots)
end

"""One exact CRT-routed Newton--Schulz step `X*(2I - A*X)`."""
function ozaki_newton_schulz_step(A::AbstractMatrix{<:Integer},
                                  X::AbstractMatrix{<:Integer},
                                  moduli::AbstractVector{<:Integer})
    AX = ozaki_crt_gemm(A, X, moduli)
    Y = 2 .* Matrix{BigInt}(I, size(A, 1), size(A, 1)) .- AX
    return ozaki_crt_gemm(X, Y, moduli)
end

"""Run a fixed number of exact CRT-routed Newton--Schulz iterations."""
function ozaki_newton_schulz_iter(A::AbstractMatrix{<:Integer},
                                  X0::AbstractMatrix{<:Integer}, steps::Integer,
                                  moduli::AbstractVector{<:Integer})
    steps >= 0 || throw(DomainError(steps, "iteration count must be nonnegative"))
    X = _big_matrix(X0)
    for _ in 1:steps
        X = ozaki_newton_schulz_step(A, X, moduli)
    end
    return X
end

"""
    ozaki_cline_drazin_lift(A, G, index, steps, moduli)

Evaluate the finite Cline lift `A^k * NS(A^(2k+1),G,steps) * A^k` using
exact CRT GEMMs for the two products at every iterative step. The two outer
Cline multiplications use exact BigInt arithmetic, matching the Lean theorem's
carrier and its explicit boundary between certified integer products and a
hardware implementation.
"""
function ozaki_cline_drazin_lift(A::AbstractMatrix{<:Integer},
                                G::AbstractMatrix{<:Integer}, index::Integer,
                                steps::Integer, moduli::AbstractVector{<:Integer})
    index >= 0 || throw(DomainError(index, "index must be nonnegative"))
    k = Int(index)
    A0, G0 = _big_matrix(A), _big_matrix(G)
    size(A0, 1) == size(A0, 2) || throw(DimensionMismatch("A must be square"))
    size(G0) == size(A0) || throw(DimensionMismatch("seed must match A"))
    B = A0^(2k + 1)
    X = ozaki_newton_schulz_iter(B, G0, steps, moduli)
    return A0^k * X * A0^k
end

end # module

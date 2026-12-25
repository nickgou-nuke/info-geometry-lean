"""
    EightArchetypes

Pure Julia (stdlib-only) exact reference implementation of the eight mathematical
archetypes formalized in `lean/InfoGeometry/Archetypes/`.
"""
module EightArchetypes

using LinearAlgebra

export
    # Archetype 1: Punctured Celestial Spheres
    ZERO_PUNCTURE, ONE_PUNCTURE, INFINITY_PUNCTURE,
    celestial_direction, chart_inverse, celestial_lift, interval_sq,
    future_null_chart_params, s3_exchange, s3_inversion,
    cross_ratio, cross_ratio_4, punctured_to_conf3,
    # Archetype 2: de Rham Cohomology
    LaurentPoly, laurent_diff, laurent_primitive, laurent_const_coeff,
    laurent_inversion, laurent_h1_pullback, laurent_decomposition,
    edge_form_n, wedge_2form,
    # Archetype 3: Log Monodromy
    u_log, deck_up, deck_down,
    jordan_nilpotent, lower_jordan_nilpotent, unipotent_shear, unipotent_monodromy,
    LOG_SHEAR_BASE, lcft_phase, lcft_phase_z,
    hadjiivanov_monodromy, hadjiivanov_monodromy_z,
    # Archetype 4: Holography ("a sphere with the stars")
    incidence_lift, in_incidence_space, shared_twistor_witness,
    code_projector, holographic_encode, holographic_pullback,
    # Archetype 5: The Two Sheets
    fundamental_symmetry, sheet_parity, cl11_projectors, krein_swap,
    cross_ratios_double_cover, double_cover_discriminant, reconstruction_poly_eval,
    # Archetype 6: DeWitt-Pierce Split
    peirce_soul_lr, peirce_soul_rl, peirce_body, peirce_soul, peirce_grading_G,
    idempotency_defect, cone_plus, cone_minus, gen_v,
    super_trace, super_bracket, berezinian, super_lu_factors,
    # Archetype 7: Projective Encoding of the Nucleus
    ColorVec3, dot3, cross3, det3,
    SplitOctonion, oct_zero, oct_one, oct_e1, oct_e2, para_symplectic_k0,
    oct_quark, oct_antiquark, oct_U1, oct_U2, oct_U3,
    oct_add, oct_sub, oct_neg, oct_scale, oct_mul, associator, symm_triple,
    in_nucleus_witness, projective_ray_eq,
    # Archetype 8: Contextual Meaning
    trace_pairing, diag_company_profile, full_company_profile,
    diag_company_separates, full_company_separates,
    FiniteCategory, finite_cat_yoneda_hom_bijection, yoneda_isomorphic_check

# ==============================================================================
# Archetype 1: Punctured Celestial Spheres
# Matches: RealPuncturedCelestialCone.lean, RealCelestialPunctureLorentz.lean,
#          AnharmonicPunctures.lean, CrossRatio.lean
# ==============================================================================

const ZERO_PUNCTURE = [0, 0, -1]
const ONE_PUNCTURE = [1, 0, 0]
const INFINITY_PUNCTURE = [0, 0, 1]

"""
    celestial_direction(u, v) -> Vector

Stereographic projection from the plane `(u, v)` to the unit two-sphere
`S² ⊂ ℝ³`, matching `RealPuncturedCelestialCone.celestialDirection`.
"""
function celestial_direction(u::Real, v::Real)
    d = 1 + u^2 + v^2
    return [(2 * u) / d, (2 * v) / d, (u^2 + v^2 - 1) / d]
end

"""
    chart_inverse(n::AbstractVector) -> Tuple

Inverse stereographic chart away from `infinityPuncture = [0, 0, 1]`,
matching `RealPuncturedCelestialCone.chartInverse`.
"""
function chart_inverse(n::AbstractVector)
    length(n) == 3 || throw(ArgumentError("Celestial sphere vector must have length 3"))
    denom = 1 - n[3]
    iszero(denom) && throw(DomainError(n, "chart_inverse undefined at infinity puncture n[3] = 1"))
    return (n[1] / denom, n[2] / denom)
end

"""
    celestial_lift(u, v) -> Vector

Future null vector `(t, x, y, z)` in `ℝ⁴`, matching
`RealCelestialPunctureLorentz.celestialLift`.
"""
function celestial_lift(u::Real, v::Real)
    return [1 + u^2 + v^2, 2 * u, 2 * v, u^2 + v^2 - 1]
end

"""
    interval_sq(X::AbstractVector)

Minkowski quadratic form `t² - x² - y² - z²`, matching `intervalSq`.
"""
function interval_sq(X::AbstractVector)
    length(X) == 4 || throw(ArgumentError("Minkowski 4-vector must have length 4"))
    return X[1]^2 - X[2]^2 - X[3]^2 - X[4]^2
end

"""
    future_null_chart_params(X::AbstractVector) -> Tuple{Any, Tuple{Any, Any}}

Recovers the unique `(a, (u, v))` with `X = a * celestial_lift(u, v)` for
future null `X` away from the infinity ray (`X[1] != X[4]`), matching
`RealPuncturedCelestialCone.future_null_chart_unique`.
"""
function future_null_chart_params(X::AbstractVector)
    length(X) == 4 || throw(ArgumentError("Minkowski 4-vector must have length 4"))
    denom = X[1] - X[4]
    iszero(denom) && throw(DomainError(X, "Future null ray lies on omitted infinity generator"))
    a = denom / 2
    u = X[2] / denom
    v = X[3] / denom
    return (a, (u, v))
end

"""
    s3_exchange(z)

Puncture transposition `z ↦ 1 - z` on `ℂ \\ {0, 1}`, matching `AnharmonicPunctures.exchange`.
"""
function s3_exchange(z)
    (iszero(z) || iszero(z - 1)) && throw(DomainError(z, "Point must avoid punctures {0, 1}"))
    return 1 - z
end

"""
    s3_inversion(z)

Puncture transposition `z ↦ z⁻¹` on `ℂ \\ {0, 1}`, matching `AnharmonicPunctures.inversion`.
"""
function s3_inversion(z)
    (iszero(z) || iszero(z - 1)) && throw(DomainError(z, "Point must avoid punctures {0, 1}"))
    return inv(z)
end

"""
    cross_ratio(a, b, c, d)

Projective cross-ratio `((a - b) * (c - d)) / ((a - c) * (b - d))`, matching
`InfoGeometry.Projective.crossRatio`.
"""
function cross_ratio(a, b, c, d)
    denom = (a - c) * (b - d)
    iszero(denom) && throw(DomainError((a, b, c, d), "Coincident cross-ratio denominator"))
    return ((a - b) * (c - d)) / denom
end

"""
    cross_ratio_4(z::AbstractVector)

Cross-ratio on a 4-point configuration `ConfN K 4`, requiring pairwise distinct entries.
"""
function cross_ratio_4(z::AbstractVector)
    length(z) == 4 || throw(ArgumentError("ConfN 4 configuration must have length 4"))
    for i in 1:4, j in (i+1):4
        z[i] == z[j] && throw(DomainError(z, "Configuration punctures must be pairwise distinct (z[$i] == z[$j])"))
    end
    return cross_ratio(z[1], z[2], z[3], z[4])
end

"""
    punctured_to_conf3(z) -> Vector

Embeds `z ∈ K \\ {0, 1}` into `ConfN K 3` as `[0, 1, z]`.
"""
function punctured_to_conf3(z)
    (iszero(z) || iszero(z - 1)) && throw(DomainError(z, "Point must avoid punctures {0, 1}"))
    T = typeof(z)
    return T[zero(T), one(T), z]
end

# ==============================================================================
# Archetype 2: de Rham Cohomology
# Matches: PuncturedAffineLogDeRhamBridge.lean, ThreePointLogarithmicForms.lean
# ==============================================================================

"""
    LaurentPoly{T}

Exact sparse Laurent polynomial `∑ c_n T^n` represented by integer exponents `n ∈ ℤ`.
"""
struct LaurentPoly{T}
    coeffs::Dict{Int, T}
    function LaurentPoly{T}(d::Dict{Int, T}) where {T}
        cleaned = Dict{Int, T}()
        for (k, v) in d
            if !iszero(v)
                cleaned[k] = v
            end
        end
        return new{T}(cleaned)
    end
end

LaurentPoly(d::Dict{Int, T}) where {T} = LaurentPoly{T}(d)
LaurentPoly{T}(pairs::Pair{Int, T}...) where {T} = LaurentPoly{T}(Dict{Int, T}(pairs...))

Base.:(==)(f::LaurentPoly, g::LaurentPoly) = f.coeffs == g.coeffs

function Base.:+(f::LaurentPoly{T}, g::LaurentPoly{S}) where {T, S}
    U = promote_type(T, S)
    out = Dict{Int, U}()
    for (k, v) in f.coeffs
        out[k] = get(out, k, zero(U)) + convert(U, v)
    end
    for (k, v) in g.coeffs
        out[k] = get(out, k, zero(U)) + convert(U, v)
    end
    return LaurentPoly{U}(out)
end

function Base.:-(f::LaurentPoly{T}, g::LaurentPoly{S}) where {T, S}
    U = promote_type(T, S)
    out = Dict{Int, U}()
    for (k, v) in f.coeffs
        out[k] = get(out, k, zero(U)) + convert(U, v)
    end
    for (k, v) in g.coeffs
        out[k] = get(out, k, zero(U)) - convert(U, v)
    end
    return LaurentPoly{U}(out)
end

"""
    laurent_diff(f::LaurentPoly)

Algebraic logarithmic differential `T ∂_T`: maps `∑ c_n T^n ↦ ∑ (n * c_n) T^n`,
matching `PuncturedAffineLogDeRhamBridge.logarithmicDifferential`.
"""
function laurent_diff(f::LaurentPoly{T}) where {T}
    out = Dict{Int, T}()
    for (n, c) in f.coeffs
        if n != 0
            out[n] = T(n) * c
        end
    end
    return LaurentPoly{T}(out)
end

"""
    laurent_primitive(f::LaurentPoly)

Constructive primitive on nonzero modes: maps `c_n T^n ↦ (c_n / n) T^n` for `n ≠ 0`
and `0` for `n = 0`, matching `PuncturedAffineLogDeRhamBridge.logarithmicPrimitive`.
"""
function laurent_primitive(f::LaurentPoly{T}) where {T}
    U = typeof(zero(T) / 1)
    out = Dict{Int, U}()
    for (n, c) in f.coeffs
        if n != 0
            out[n] = c / U(n)
        end
    end
    return LaurentPoly{U}(out)
end

"""
    laurent_const_coeff(f::LaurentPoly)

Extracts the constant coefficient (`H¹` period readout), matching
`PuncturedAffineLogDeRhamBridge.constantCoeff`.
"""
function laurent_const_coeff(f::LaurentPoly{T}) where {T}
    return get(f.coeffs, 0, zero(T))
end

"""
    laurent_inversion(f::LaurentPoly)

Degree-0 involution `T ↦ T⁻¹` mapping mode `n` to `-n`.
"""
function laurent_inversion(f::LaurentPoly{T}) where {T}
    out = Dict{Int, T}()
    for (n, c) in f.coeffs
        out[-n] = c
    end
    return LaurentPoly{T}(out)
end

"""
    laurent_h1_pullback(f::LaurentPoly)

Degree-1 cochain pullback under `T ↦ T⁻¹`: `-laurent_inversion(f)`, inducing
`-id` on `H¹(ℂˣ)`.
"""
function laurent_h1_pullback(f::LaurentPoly{T}) where {T}
    out = Dict{Int, T}()
    for (n, c) in f.coeffs
        out[-n] = -c
    end
    return LaurentPoly{T}(out)
end

"""
    laurent_decomposition(f::LaurentPoly) -> Tuple{LaurentPoly, LaurentPoly}

Decomposes `f = C(constantCoeff f) + logarithmicDifferential(logarithmicPrimitive f)`.
"""
function laurent_decomposition(f::LaurentPoly{T}) where {T}
    c0 = laurent_const_coeff(f)
    U = typeof(zero(T) / 1)
    const_part = LaurentPoly{U}(Dict(0 => convert(U, c0)))
    exact_part = laurent_diff(laurent_primitive(f))
    return (const_part, exact_part)
end

"""
    edge_form_n(z::AbstractVector, i::Int, j::Int) -> Function

Returns the covector `v ↦ (v[i] - v[j]) / (z[i] - z[j])` on `K^n`, matching
`edgeFormN` (and `ThreePointLogarithmicForms.edgeForm` for `n = 3`).
Throws `DomainError` if `z[i] == z[j]`.
"""
function edge_form_n(z::AbstractVector, i::Int, j::Int)
    n = length(z)
    (1 <= i <= n && 1 <= j <= n) || throw(BoundsError(z, (i, j)))
    denom = z[i] - z[j]
    iszero(denom) && throw(DomainError((i, j, z[i], z[j]), "Coincident punctures: z[$i] == z[$j]"))
    return v -> begin
        length(v) == n || throw(ArgumentError("Tangent vector length $(length(v)) != $n"))
        return (v[i] - v[j]) / denom
    end
end

"""
    wedge_2form(a::Function, b::Function) -> Function

Alternating 2-form `(v, w) ↦ a(v)*b(w) - a(w)*b(v)`, matching
`ThreePointLogarithmicForms.wedge`.
"""
function wedge_2form(a::Function, b::Function)
    return (v, w) -> a(v) * b(w) - a(w) * b(v)
end

# ==============================================================================
# Archetype 3: Log Monodromy
# Matches: UniversalCoverLog.lean, LogCftMonodromy.lean
# ==============================================================================

"""
    u_log(z::Complex, n::Integer) -> ComplexF64

Universal cover logarithm `Complex.log(z) + 2πi * n`, matching
`UniversalCoverLog.uLog`.
"""
function u_log(z::Number, n::Integer)
    iszero(z) && throw(DomainError(z, "Universal cover log undefined at z = 0"))
    return log(ComplexF64(z)) + (2 * pi * im) * ComplexF64(n)
end

deck_up(z::Number, n::Integer) = (z, Int(n) + 1)
deck_down(z::Number, n::Integer) = (z, Int(n) - 1)

"""
    jordan_nilpotent(::Type{T}=ComplexF64) -> Matrix{T}

Nilpotent shear `N = [0 1; 0 0]` with `N² = 0`, matching `LogCftMonodromy.jordanNilpotent`.
"""
jordan_nilpotent(::Type{T}=ComplexF64) where {T} = T[0 1; 0 0]

"""
    lower_jordan_nilpotent(::Type{T}=ComplexF64) -> Matrix{T}

Transposed nilpotent shear `[0 0; 1 0]`, matching `LogCftMonodromy.lowerJordanNilpotent`.
"""
lower_jordan_nilpotent(::Type{T}=ComplexF64) where {T} = T[0 0; 1 0]

"""
    unipotent_shear(p) -> Matrix

Matrix `I + p * N = [1 p; 0 1]`, matching `unipotentShear`.
"""
function unipotent_shear(p::Number)
    T = typeof(p + zero(p))
    return T[one(T) convert(T, p); zero(T) one(T)]
end

"""
    unipotent_monodromy(p, n::Integer) -> Matrix

Group homomorphism `Multiplicative ℤ →* GL₂` sending `n` to `(I + p*N)^n = I + (n*p)*N`.
"""
function unipotent_monodromy(p::Number, n::Integer)
    T = typeof(p + zero(p))
    return T[one(T) T(n) * p; zero(T) one(T)]
end

const LOG_SHEAR_BASE = -2 * pi * im

"""
    lcft_phase(h) -> ComplexF64

`exp(-2πi * h)`, matching `LogCftMonodromy.lcftPhase`.
"""
lcft_phase(h::Number) = exp(-2 * pi * im * ComplexF64(h))

"""
    lcft_phase_z(h, n::Integer) -> ComplexF64

Integer-indexed phase `exp(-2πi * h * n)`, matching `lcftPhaseZ`.
"""
lcft_phase_z(h::Number, n::Integer) = exp(-2 * pi * im * ComplexF64(h) * ComplexF64(n))

"""
    hadjiivanov_monodromy(h) -> Matrix{ComplexF64}

One-wrap Hadjiivanov monodromy `phase * (I + logShearBase * N)`, matching
`LogCftMonodromy.hadjiivanovMonodromy`.
"""
function hadjiivanov_monodromy(h::Number)
    ph = lcft_phase(h)
    return ph * (Matrix{ComplexF64}(I, 2, 2) + LOG_SHEAR_BASE * jordan_nilpotent(ComplexF64))
end

"""
    hadjiivanov_monodromy_z(h, n::Integer) -> Matrix{ComplexF64}

`ℤ`-monodromy representation `lcft_phase_z(h, n) * (I + n * LOG_SHEAR_BASE * N)`,
matching `hadjiivanovMonodromyZ`. Works for negative, zero, and positive `n`.
"""
function hadjiivanov_monodromy_z(h::Number, n::Integer)
    ph = lcft_phase_z(h, n)
    return ph * (Matrix{ComplexF64}(I, 2, 2) + (ComplexF64(n) * LOG_SHEAR_BASE) * jordan_nilpotent(ComplexF64))
end

# ==============================================================================
# Archetype 4: Holography ("a sphere with the stars")
# Matches: RealTwistorIncidence.lean, HolographicTensorNetwork.lean
# ==============================================================================

"""
    incidence_lift(x::AbstractMatrix, pi_vec::AbstractVector) -> Tuple{Vector, Vector}

Maps spinor `π` to `(x * π, π)`, matching `RealTwistorIncidence.incidenceMap`.
"""
function incidence_lift(x::AbstractMatrix, pi_vec::AbstractVector)
    return (x * pi_vec, collect(pi_vec))
end

"""
    in_incidence_space(x::AbstractMatrix, omega::AbstractVector, pi_vec::AbstractVector; tol=1e-10) -> Bool

Checks `ω == x * π`, matching `RealTwistorIncidence.mem_incidenceSpace`.
"""
function in_incidence_space(x::AbstractMatrix, omega::AbstractVector, pi_vec::AbstractVector; tol::Real=1e-10)
    diff = omega - x * pi_vec
    if eltype(diff) <: Union{Rational, Integer}
        return all(iszero, diff)
    else
        return norm(diff) <= tol
    end
end

# Exact/tolerant RREF nullspace vector finder (stdlib-only, works on Rational{BigInt} and Float64)
function _nullspace_witness(M::AbstractMatrix{T}; tol::Real=1e-10) where {T}
    m, n = size(M)
    is_exact = T <: Union{Rational, Integer}
    U = is_exact ? Rational{BigInt} : promote_type(T, Float64)
    A = Matrix{U}(M)
    pivots = Int[]
    row = 1
    for col in 1:n
        row > m && break
        piv = 0
        if is_exact
            for r in row:m
                if !iszero(A[r, col])
                    piv = r
                    break
                end
            end
        else
            best = tol
            for r in row:m
                av = abs(A[r, col])
                if av > best
                    best = av
                    piv = r
                end
            end
        end
        piv == 0 && continue
        if piv != row
            A[[row, piv], :] = A[[piv, row], :]
        end
        invp = inv(A[row, col])
        A[row, :] .*= invp
        for r in 1:m
            r == row && continue
            factor = A[r, col]
            if (is_exact && !iszero(factor)) || (!is_exact && abs(factor) > tol)
                A[r, :] .-= factor .* A[row, :]
            end
        end
        push!(pivots, col)
        row += 1
    end
    length(pivots) == n && return nothing
    free_col = first(setdiff(1:n, pivots))
    v = zeros(U, n)
    v[free_col] = one(U)
    for (r, pcol) in enumerate(pivots)
        v[pcol] = -A[r, free_col]
    end
    return v
end

"""
    shared_twistor_witness(x::AbstractMatrix, y::AbstractMatrix; tol=1e-10)

Returns a nonzero shared twistor `(ω, π)` in `incidenceSpace(x) ∩ incidenceSpace(y)`
iff `x - y` has a nonzero kernel vector (`det(x - y) == 0` in `2×2`), or `nothing`
if their celestial star skies do not intersect. Matches `shared_nonzero_twistor_iff`.
"""
function shared_twistor_witness(x::AbstractMatrix, y::AbstractMatrix; tol::Real=1e-10)
    size(x) == size(y) || throw(ArgumentError("Operator matrices must have identical dimensions"))
    pi_vec = _nullspace_witness(x - y; tol=tol)
    isnothing(pi_vec) && return nothing
    return incidence_lift(x, pi_vec)
end

"""
    code_projector(W, W_adj)

Code subspace projector `P = W * W_adj`.
"""
code_projector(W::AbstractMatrix, W_adj::AbstractMatrix) = W * W_adj

"""
    holographic_encode(W, W_adj, O_bulk)

Boundary encoding `W * O_bulk * W_adj`, matching `HolographicTensorNetwork.operator_reconstruction_fidelity`.
"""
holographic_encode(W::AbstractMatrix, W_adj::AbstractMatrix, O_bulk::AbstractMatrix) =
    W * O_bulk * W_adj

"""
    holographic_pullback(W, W_adj, O_bdry)

Code-subspace pullback `W_adj * O_bdry * W`, recovering `O_bulk` when `W_adj * W == I`.
"""
holographic_pullback(W::AbstractMatrix, W_adj::AbstractMatrix, O_bdry::AbstractMatrix) =
    W_adj * O_bdry * W

# ==============================================================================
# Archetype 5: The Two Sheets
# Matches: ChiralStokesPauliBasis.lean, HestenesKreinFinite.lean,
#          PuncturedCrossRatioDoubleCover.lean
# ==============================================================================

fundamental_symmetry(::Type{T}=ComplexF64) where {T} = T[0 1; 1 0]
sheet_parity(::Type{T}=ComplexF64) where {T} = T[1 0; 0 -1]

"""
    cl11_projectors(J::AbstractMatrix, Sigma::AbstractMatrix) -> Tuple{Matrix, Matrix}

Given anticommuting involutions `J² = I`, `Σ² = I`, `J*Σ + Σ*J = 0`, constructs
the orthogonal chiral sheet projectors `PL = (I + Σ) / 2` and `PR = (I - Σ) / 2`.
"""
function cl11_projectors(J::AbstractMatrix, Sigma::AbstractMatrix)
    size(J) == size(Sigma) || throw(ArgumentError("J and Sigma must have identical dimensions"))
    n = size(J, 1)
    I_n = Matrix{eltype(Sigma)}(I, n, n)
    J * J == I_n || throw(ArgumentError("J must satisfy J^2 = I"))
    Sigma * Sigma == I_n || throw(ArgumentError("Sigma must satisfy Sigma^2 = I"))
    iszero(J * Sigma + Sigma * J) || throw(ArgumentError("J and Sigma must anticommute: J*Sigma + Sigma*J = 0"))
    PL = (I_n + Sigma) / 2
    PR = (I_n - Sigma) / 2
    return (PL, PR)
end

"""
    krein_swap(J::AbstractMatrix, X::AbstractMatrix)

Two-sheet Krein involution `X ↦ J * X * J`, matching `TwoSheetKreinStageSystem.kreinAction`.
"""
krein_swap(J::AbstractMatrix, X::AbstractMatrix) = J * X * J

"""
    cross_ratios_double_cover(z, w) -> Tuple

Polynomial double-cover map `(u, v) = (z * w, (1 - z) * (1 - w))`, matching
`PuncturedCrossRatioDoubleCover.crossRatios`.
"""
cross_ratios_double_cover(z, w) = (z * w, (1 - z) * (1 - w))

"""
    double_cover_discriminant(z, w)

Coefficient discriminant `(1 + u - v)² - 4u` of the reconstruction polynomial,
identically equal to `(z - w)²`.
"""
function double_cover_discriminant(z, w)
    u, v = cross_ratios_double_cover(z, w)
    return (1 + u - v)^2 - 4 * u
end

"""
    reconstruction_poly_eval(u, v, x)

Evaluates `x² - (1 + u - v) x + u`.
"""
reconstruction_poly_eval(u, v, x) = x^2 - (1 + u - v) * x + u

# ==============================================================================
# Archetype 6: DeWitt-Pierce Split
# Matches: DeWittPeirceSuperalgebra.lean, PeirceDefectBridge.lean,
#          PeirceDeWittSupertraceBerezinian.lean, BerezinianDecomposition.lean
# ==============================================================================

function _id_like(X::AbstractMatrix)
    n = size(X, 1)
    return Matrix{eltype(X)}(I, n, n)
end

"""
    peirce_soul_lr(P, X)

Left-to-right chiral bimodule `P * X * (I - P)`, matching `soul_LR`.
"""
peirce_soul_lr(P::AbstractMatrix, X::AbstractMatrix) = P * X * (_id_like(P) - P)

"""
    peirce_soul_rl(P, X)

Right-to-left chiral bimodule `(I - P) * X * P`, matching `soul_RL`.
"""
peirce_soul_rl(P::AbstractMatrix, X::AbstractMatrix) = (_id_like(P) - P) * X * P

"""
    peirce_body(P, X)

DeWitt body projection `P * X * P + (I - P) * X * (I - P)`, matching `body` and `evenGrade`.
"""
function peirce_body(P::AbstractMatrix, X::AbstractMatrix)
    Q = _id_like(P) - P
    return P * X * P + Q * X * Q
end

"""
    peirce_soul(P, X)

DeWitt soul projection `P * X * (I - P) + (I - P) * X * P`, matching `soul` and `oddGrade`.
"""
peirce_soul(P::AbstractMatrix, X::AbstractMatrix) = peirce_soul_lr(P, X) + peirce_soul_rl(P, X)

"""
    peirce_grading_G(P)

Chiral grading involution `G = P - (I - P) = 2P - I`, matching `DeWittPeirceSuperalgebra.G`.
"""
peirce_grading_G(P::AbstractMatrix) = P - (_id_like(P) - P)

"""
    idempotency_defect(X)

`X * X - X`, matching `IdempotentGraphGrassmannian.idempotencyDefect`.
"""
idempotency_defect(X::AbstractMatrix) = X * X - X

cone_plus(P::AbstractMatrix, A::AbstractMatrix) = P * A * (_id_like(P) - P)
cone_minus(P::AbstractMatrix, C::AbstractMatrix) = (_id_like(P) - P) * C * P

"""
    gen_v(P, A, C)

Tetraktys Jordan mass `V = N₊ * N₋ + N₋ * N₊`, matching `PeirceSpine.genV`.
"""
function gen_v(P::AbstractMatrix, A::AbstractMatrix, C::AbstractMatrix)
    np = cone_plus(P, A)
    nm = cone_minus(P, C)
    return np * nm + nm * np
end

"""
    super_trace(M::AbstractMatrix)

Graded supertrace `M[1, 1] - M[2, 2]` on `2×2` matrices (matching `WeylBerezinian.superTrace`),
or `tr(top-left half) - tr(bottom-right half)` for even-dimension `2k×2k` matrices.
"""
function super_trace(M::AbstractMatrix)
    m, n = size(M)
    (m == n && iseven(m)) || throw(ArgumentError("super_trace requires an even square matrix"))
    k = m ÷ 2
    return sum(M[i, i] for i in 1:k) - sum(M[i, i] for i in (k+1):m)
end

function _koszul_sign(p::Symbol, q::Symbol)
    (p in (:even, :odd) && q in (:even, :odd)) || throw(ArgumentError("Parity must be :even or :odd"))
    return (p == :odd && q == :odd) ? -1 : 1
end

"""
    super_bracket(p::Symbol, q::Symbol, X::AbstractMatrix, Y::AbstractMatrix)

Graded supercommutator `X * Y - (-1)^{pq} Y * X`, matching `ChakravalaGA.superBracket`.
"""
function super_bracket(p::Symbol, q::Symbol, X::AbstractMatrix, Y::AbstractMatrix)
    return X * Y - _koszul_sign(p, q) * (Y * X)
end

"""
    berezinian(M::AbstractMatrix, invD)

Schur-complement Berezinian `(M[1, 1] - M[1, 2] * invD * M[2, 1]) * invD`,
matching `Berezinian.berezinian`.
"""
function berezinian(M::AbstractMatrix, invD)
    size(M) == (2, 2) || throw(ArgumentError("2x2 berezinian requires a 2x2 matrix"))
    return (M[1, 1] - M[1, 2] * invD * M[2, 1]) * invD
end

berezinian(M::AbstractMatrix) = berezinian(M, inv(M[2, 2]))

"""
    super_lu_factors(M::AbstractMatrix, invD) -> Tuple{Matrix, Matrix, Matrix}

Returns `(L, H, R)` trifactor decomposition of `2×2` supermatrix `M`, matching
`BerezinianDecomposition.factorL`, `factorH`, `factorR`.
"""
function super_lu_factors(M::AbstractMatrix, invD)
    size(M) == (2, 2) || throw(ArgumentError("super_lu_factors requires a 2x2 matrix"))
    T = typeof(M[1, 1] * invD)
    L = T[one(T) M[1, 2] * invD; zero(T) one(T)]
    H = T[M[1, 1] - M[1, 2] * invD * M[2, 1] zero(T); zero(T) M[2, 2]]
    R = T[one(T) zero(T); invD * M[2, 1] one(T)]
    return (L, H, R)
end

# ==============================================================================
# Archetype 7: Projective Encoding of the Nucleus
# Matches: GunaydinGurseyOctonionConfinement.lean
# ==============================================================================

struct ColorVec3{T}
    c1::T
    c2::T
    c3::T
end

Base.:(==)(u::ColorVec3, v::ColorVec3) = u.c1 == v.c1 && u.c2 == v.c2 && u.c3 == v.c3

dot3(u::ColorVec3, v::ColorVec3) = u.c1 * v.c1 + u.c2 * v.c2 + u.c3 * v.c3

cross3(u::ColorVec3, v::ColorVec3) = ColorVec3(
    u.c2 * v.c3 - u.c3 * v.c2,
    u.c3 * v.c1 - u.c1 * v.c3,
    u.c1 * v.c2 - u.c2 * v.c1,
)

det3(u1::ColorVec3, u2::ColorVec3, u3::ColorVec3) = dot3(u1, cross3(u2, u3))

Base.:+(u::ColorVec3, v::ColorVec3) = ColorVec3(u.c1 + v.c1, u.c2 + v.c2, u.c3 + v.c3)
Base.:-(u::ColorVec3, v::ColorVec3) = ColorVec3(u.c1 - v.c1, u.c2 - v.c2, u.c3 - v.c3)
Base.:-(u::ColorVec3) = ColorVec3(-u.c1, -u.c2, -u.c3)
Base.:*(k::Number, u::ColorVec3) = ColorVec3(k * u.c1, k * u.c2, k * u.c3)

"""
    SplitOctonion{T}

Günaydin–Gürsey split octonion in the `(a, u, v, b)` Peirce-Zorn basis, matching
`GunaydinGurseyOctonionConfinement.SplitOctonion`.
"""
struct SplitOctonion{T}
    a::T
    u::ColorVec3{T}
    v::ColorVec3{T}
    b::T
end

SplitOctonion(a::T1, u::ColorVec3{T2}, v::ColorVec3{T3}, b::T4) where {T1, T2, T3, T4} = begin
    T = promote_type(T1, T2, T3, T4)
    SplitOctonion{T}(convert(T, a),
                     ColorVec3{T}(convert(T, u.c1), convert(T, u.c2), convert(T, u.c3)),
                     ColorVec3{T}(convert(T, v.c1), convert(T, v.c2), convert(T, v.c3)),
                     convert(T, b))
end

Base.:(==)(X::SplitOctonion, Y::SplitOctonion) =
    X.a == Y.a && X.u == Y.u && X.v == Y.v && X.b == Y.b

oct_zero(::Type{T}=Rational{BigInt}) where {T} =
    SplitOctonion{T}(zero(T), ColorVec3(zero(T), zero(T), zero(T)), ColorVec3(zero(T), zero(T), zero(T)), zero(T))

oct_one(::Type{T}=Rational{BigInt}) where {T} =
    SplitOctonion{T}(one(T), ColorVec3(zero(T), zero(T), zero(T)), ColorVec3(zero(T), zero(T), zero(T)), one(T))

oct_e1(::Type{T}=Rational{BigInt}) where {T} =
    SplitOctonion{T}(one(T), ColorVec3(zero(T), zero(T), zero(T)), ColorVec3(zero(T), zero(T), zero(T)), zero(T))

oct_e2(::Type{T}=Rational{BigInt}) where {T} =
    SplitOctonion{T}(zero(T), ColorVec3(zero(T), zero(T), zero(T)), ColorVec3(zero(T), zero(T), zero(T)), one(T))

para_symplectic_k0(::Type{T}=Rational{BigInt}) where {T} =
    SplitOctonion{T}(one(T), ColorVec3(zero(T), zero(T), zero(T)), ColorVec3(zero(T), zero(T), zero(T)), -one(T))

oct_quark(u::ColorVec3{T}) where {T} =
    SplitOctonion{T}(zero(T), u, ColorVec3(zero(T), zero(T), zero(T)), zero(T))

oct_antiquark(v::ColorVec3{T}) where {T} =
    SplitOctonion{T}(zero(T), ColorVec3(zero(T), zero(T), zero(T)), v, zero(T))

oct_U1(::Type{T}=Rational{BigInt}) where {T} = oct_quark(ColorVec3(one(T), zero(T), zero(T)))
oct_U2(::Type{T}=Rational{BigInt}) where {T} = oct_quark(ColorVec3(zero(T), one(T), zero(T)))
oct_U3(::Type{T}=Rational{BigInt}) where {T} = oct_quark(ColorVec3(zero(T), zero(T), one(T)))

oct_neg(X::SplitOctonion) = SplitOctonion(-X.a, -X.u, -X.v, -X.b)
oct_add(X::SplitOctonion, Y::SplitOctonion) = SplitOctonion(X.a + Y.a, X.u + Y.u, X.v + Y.v, X.b + Y.b)
oct_sub(X::SplitOctonion, Y::SplitOctonion) = SplitOctonion(X.a - Y.a, X.u - Y.u, X.v - Y.v, X.b - Y.b)
oct_scale(k::Number, X::SplitOctonion) = SplitOctonion(k * X.a, k * X.u, k * X.v, k * X.b)

Base.:+(X::SplitOctonion, Y::SplitOctonion) = oct_add(X, Y)
Base.:-(X::SplitOctonion, Y::SplitOctonion) = oct_sub(X, Y)
Base.:-(X::SplitOctonion) = oct_neg(X)
Base.:*(k::Number, X::SplitOctonion) = oct_scale(k, X)

"""
    oct_mul(X::SplitOctonion, Y::SplitOctonion)

Split-octonion Zorn multiplication, matching `SplitOctonion.mul` exactly:
- `a = X.a * Y.a + dot(X.u, Y.v)`
- `u = X.a * Y.u + Y.b * X.u - (X.v × Y.v)`
- `v = Y.a * X.v + X.b * Y.v + (X.u × Y.u)`
- `b = X.b * Y.b + dot(X.v, Y.u)`
"""
function oct_mul(X::SplitOctonion, Y::SplitOctonion)
    return SplitOctonion(
        X.a * Y.a + dot3(X.u, Y.v),
        (X.a * Y.u + Y.b * X.u) - cross3(X.v, Y.v),
        (Y.a * X.v + X.b * Y.v) + cross3(X.u, Y.u),
        X.b * Y.b + dot3(X.v, Y.u),
    )
end

Base.:*(X::SplitOctonion, Y::SplitOctonion) = oct_mul(X, Y)

"""
    associator(X, Y, Z)

`(X * Y) * Z - X * (Y * Z)`, matching `SplitOctonion.associator`.
"""
associator(X::SplitOctonion, Y::SplitOctonion, Z::SplitOctonion) =
    oct_sub(oct_mul(oct_mul(X, Y), Z), oct_mul(X, oct_mul(Y, Z)))

symm_triple(X::SplitOctonion, Y::SplitOctonion, Z::SplitOctonion) =
    oct_add(oct_mul(oct_mul(X, Y), Z), oct_mul(X, oct_mul(Y, Z)))

function _split_oct_basis(::Type{T}) where {T}
    z = zero(T)
    o = one(T)
    cv0 = ColorVec3(z, z, z)
    return [
        oct_e1(T),
        oct_e2(T),
        SplitOctonion(z, ColorVec3(o, z, z), cv0, z),
        SplitOctonion(z, ColorVec3(z, o, z), cv0, z),
        SplitOctonion(z, ColorVec3(z, z, o), cv0, z),
        SplitOctonion(z, cv0, ColorVec3(o, z, z), z),
        SplitOctonion(z, cv0, ColorVec3(z, o, z), z),
        SplitOctonion(z, cv0, ColorVec3(z, z, o), z),
    ]
end

"""
    in_nucleus_witness(X::SplitOctonion) -> Bool

Verifies whether `X` lies in the associative nucleus by checking that
`[X, B_i, B_j] == [B_i, X, B_j] == [B_i, B_j, X] == 0` across all pairs of
the 8 basis elements of the split octonions. By trilinearity, this is exact
if and only if `X` associates with all triples in `𝕆_s`.
"""
function in_nucleus_witness(X::SplitOctonion{T}) where {T}
    basis = _split_oct_basis(T)
    z = oct_zero(T)
    for b1 in basis, b2 in basis
        (associator(X, b1, b2) == z &&
         associator(b1, X, b2) == z &&
         associator(b1, b2, X) == z) || return false
    end
    return true
end

function _oct_coords(X::SplitOctonion)
    return [X.a, X.u.c1, X.u.c2, X.u.c3, X.v.c1, X.v.c2, X.v.c3, X.b]
end

const _ExactScalar = Union{Integer, Rational, Complex{<:Integer}, Complex{<:Rational}}

_widen_exact(x::Integer) = BigInt(x)
_widen_exact(x::Rational) = Rational{BigInt}(x)
_widen_exact(x::Complex{<:Integer}) = Complex{BigInt}(real(x), imag(x))
_widen_exact(x::Complex{<:Rational}) = Complex{Rational{BigInt}}(real(x), imag(x))

"""
    projective_ray_eq(X::SplitOctonion, Y::SplitOctonion) -> Bool

Tests whether two nonzero split octonions represent the same point in `ℙ(𝕆_s)`
(i.e. `X = c * Y` for a nonzero scalar `c`), using exact division-free
cross-multiplication for exact scalar types and symmetric normalized comparison
for floating-point types.
"""
function projective_ray_eq(X::SplitOctonion{T1}, Y::SplitOctonion{T2};
                           rtol::Real=1e-12, atol::Real=1e-14) where {T1, T2}
    cx = _oct_coords(X)
    cy = _oct_coords(Y)
    (any(!iszero, cx) && any(!iszero, cy)) || return false
    if T1 <: _ExactScalar && T2 <: _ExactScalar
        wx = _widen_exact.(cx)
        wy = _widen_exact.(cy)
        for i in 1:7, j in (i+1):8
            wx[i] * wy[j] == wx[j] * wy[i] || return false
        end
        return true
    else
        nx = Float64(norm(cx))
        ny = Float64(norm(cy))
        (iszero(nx) || iszero(ny)) && return false
        ux = cx ./ nx
        uy = cy ./ ny
        for i in 1:7, j in (i+1):8
            isapprox(ux[i] * uy[j], ux[j] * uy[i]; rtol=rtol, atol=atol) || return false
        end
        return true
    end
end

# ==============================================================================
# Archetype 8: Contextual Meaning ("you shall know the meaning of a word by its company")
# Matches: ProjectiveNucleusContextualCompany.lean (Section 2), Yoneda
# ==============================================================================

"""
    trace_pairing(X::AbstractMatrix, B::AbstractMatrix)

Bilinear contextual pairing `tr(X * B)`.
"""
trace_pairing(X::AbstractMatrix, B::AbstractMatrix) = tr(X * B)

"""
    diag_company_profile(X::AbstractMatrix) -> Vector

Trace profile of `2×2` matrix `X` against the diagonal subalgebra basis
`{diag(1, 0), diag(0, 1)}`. Notice that off-diagonal `soul` entries are invisible!
"""
function diag_company_profile(X::AbstractMatrix)
    size(X) == (2, 2) || throw(ArgumentError("diag_company_profile expects a 2x2 matrix"))
    T = eltype(X)
    E00 = T[one(T) zero(T); zero(T) zero(T)]
    E11 = T[zero(T) zero(T); zero(T) one(T)]
    return [trace_pairing(X, E00), trace_pairing(X, E11)]
end

"""
    full_company_profile(X::AbstractMatrix) -> Vector

Trace profile of `2×2` matrix `X` against the full matrix algebra basis
`{E00, E01, E10, E11}`.
"""
function full_company_profile(X::AbstractMatrix)
    size(X) == (2, 2) || throw(ArgumentError("full_company_profile expects a 2x2 matrix"))
    T = eltype(X)
    basis = (
        T[one(T) zero(T); zero(T) zero(T)],
        T[zero(T) one(T); zero(T) zero(T)],
        T[zero(T) zero(T); one(T) zero(T)],
        T[zero(T) zero(T); zero(T) one(T)],
    )
    return [trace_pairing(X, B) for B in basis]
end

"""
    diag_company_separates(X::AbstractMatrix, Y::AbstractMatrix) -> Bool

Returns `true` iff `diag_company_profile(X) != diag_company_profile(Y)`.
"""
diag_company_separates(X::AbstractMatrix, Y::AbstractMatrix) =
    diag_company_profile(X) != diag_company_profile(Y)

"""
    full_company_separates(X::AbstractMatrix, Y::AbstractMatrix) -> Bool

Returns `true` iff `full_company_profile(X) != full_company_profile(Y)`.
"""
full_company_separates(X::AbstractMatrix, Y::AbstractMatrix) =
    full_company_profile(X) != full_company_profile(Y)

"""
    FiniteCategory

Explicit finite category with objects `1:n`, morphism IDs `Dict{(Int,Int), Vector{Symbol}}`,
identity map `id_of`, and composition table `comp`.
"""
struct FiniteCategory
    n_objects::Int
    homs::Dict{Tuple{Int, Int}, Vector{Symbol}}
    id_of::Dict{Int, Symbol}
    comp::Dict{Tuple{Symbol, Symbol}, Symbol}
end

"""
    finite_cat_yoneda_hom_bijection(C::FiniteCategory, X::Int, Y::Int)

Constructs all natural transformations `yoneda(X) ⟶ yoneda(Y)` explicitly by
naturality over `Cᵒᵖ`, verifies that `Yoneda` gives an exact bijection
`(X ⟶ Y) ≃ (yoneda(X) ⟶ yoneda(Y))`, and returns `(hom_count, nat_trans_count, bijective)`.
"""
function finite_cat_yoneda_hom_bijection(C::FiniteCategory, X::Int, Y::Int)
    objs = 1:C.n_objects
    # A natural transformation α : Hom(-, X) => Hom(-, Y) is a family of maps
    # α_Z : Hom(Z, X) -> Hom(Z, Y) for each Z in objs.
    # Enumerate all families (for small finite categories) and filter by naturality:
    # for every f : W -> Z and g : Z -> X, α_W(g ∘ f) == α_Z(g) ∘ f.
    hom_ZX = [get(C.homs, (Z, X), Symbol[]) for Z in objs]
    hom_ZY = [get(C.homs, (Z, Y), Symbol[]) for Z in objs]

    # Build all possible functions α_Z : hom_ZX[Z] -> hom_ZY[Z] for each Z
    per_obj_maps = Vector{Vector{Dict{Symbol, Symbol}}}()
    for Z in objs
        dom = hom_ZX[Z]
        cod = hom_ZY[Z]
        if isempty(dom)
            push!(per_obj_maps, [Dict{Symbol, Symbol}()])
        elseif isempty(cod)
            push!(per_obj_maps, Dict{Symbol, Symbol}[])
        else
            maps_Z = Dict{Symbol, Symbol}[]
            for choice in Iterators.product(ntuple(_ -> cod, length(dom))...)
                push!(maps_Z, Dict(dom[k] => choice[k] for k in eachindex(dom)))
            end
            push!(per_obj_maps, maps_Z)
        end
    end

    nat_transforms = Vector{Vector{Dict{Symbol, Symbol}}}()
    if !any(isempty, per_obj_maps)
        for family in Iterators.product(per_obj_maps...)
            alpha = collect(family)
            is_nat = true
            for W in objs, Z in objs
                for f in get(C.homs, (W, Z), Symbol[])
                    for g in hom_ZX[Z]
                        gf = C.comp[(g, f)]
                        lhs = alpha[W][gf]
                        rhs = C.comp[(alpha[Z][g], f)]
                        if lhs != rhs
                            is_nat = false
                            break
                        end
                    end
                    is_nat || break
                end
                is_nat || break
            end
            is_nat && push!(nat_transforms, alpha)
        end
    end

    # Yoneda forward map: h ∈ Hom(X, Y) ↦ (Z ↦ (g ↦ h ∘ g))
    hom_XY = get(C.homs, (X, Y), Symbol[])
    yoneda_images = Set{Vector{Dict{Symbol, Symbol}}}()
    for h in hom_XY
        img = [Dict(g => C.comp[(h, g)] for g in hom_ZX[Z]) for Z in objs]
        push!(yoneda_images, img)
    end

    # Inverse map: α ↦ α_X(id_X)
    idX = C.id_of[X]
    recovered_homs = Symbol[alpha[X][idX] for alpha in nat_transforms]

    bijective = (length(hom_XY) == length(nat_transforms)) &&
                (length(yoneda_images) == length(hom_XY)) &&
                (Set(recovered_homs) == Set(hom_XY)) &&
                all(alpha in yoneda_images for alpha in nat_transforms)

    return (
        hom_count = length(hom_XY),
        nat_trans_count = length(nat_transforms),
        bijective = bijective,
        homs = hom_XY,
        recovered_homs = recovered_homs,
    )
end

function _has_iso(C::FiniteCategory, X::Int, Y::Int)
    idX = C.id_of[X]
    idY = C.id_of[Y]
    for f in get(C.homs, (X, Y), Symbol[]), g in get(C.homs, (Y, X), Symbol[])
        if C.comp[(g, f)] == idX && C.comp[(f, g)] == idY
            return true
        end
    end
    return false
end

"""
    yoneda_isomorphic_check(C::FiniteCategory, X::Int, Y::Int)

Verifies `X ≅ Y ↔ yoneda(X) ≅ yoneda(Y)` in `FiniteCategory` `C`.
"""
function yoneda_isomorphic_check(C::FiniteCategory, X::Int, Y::Int)
    obj_iso = _has_iso(C, X, Y)
    res_XY = finite_cat_yoneda_hom_bijection(C, X, Y)
    res_YX = finite_cat_yoneda_hom_bijection(C, Y, X)
    # Using full faithfulness, α : y(X) -> y(Y) and β : y(Y) -> y(X) invert iff their Yoneda preimages invert
    idX = C.id_of[X]
    idY = C.id_of[Y]
    yoneda_iso = any(
        C.comp[(g, f)] == idX && C.comp[(f, g)] == idY
        for f in res_XY.recovered_homs for g in res_YX.recovered_homs
    )
    return (obj_iso = obj_iso, yoneda_iso = yoneda_iso, equivalent = (obj_iso == yoneda_iso))
end

end # module EightArchetypes

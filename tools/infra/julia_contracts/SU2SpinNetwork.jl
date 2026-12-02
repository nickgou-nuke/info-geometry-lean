# SU2SpinNetwork.jl
# Self-contained exact-twice-j SU(2) representation theory, Condon-Shortley Clebsch-Gordan,
# Wigner 3j/6j symbols, explicit tetrahedral spin-network tensor contractions, and SU(2) D-matrices.

module SU2SpinNetwork

using LinearAlgebra

export triangle_ok, m_values, clebsch_gordan, wigner3j, wigner6j,
       contract_tetrahedron_network, recoupling_matrix_direct,
       su2_generators, su2_rep_matrix, su2_rep_matrix_angles

@inline function _is_valid_jm(tj::Int, tm::Int)::Bool
    tj >= 0 && -tj <= tm <= tj && iseven(tj - tm)
end

"Triangle condition and integer sum `(2j1 + 2j2 + 2j3)` even."
@inline function triangle_ok(tj1::Int, tj2::Int, tj3::Int)::Bool
    tj1 >= 0 && tj2 >= 0 && tj3 >= 0 || return false
    iseven(tj1 + tj2 + tj3) || return false
    abs(tj1 - tj2) <= tj3 <= tj1 + tj2
end

"Descending magnetic quantum numbers `2m = tj, tj-2, ..., -tj`."
m_values(tj::Int) = collect(tj:-2:-tj)

@inline _neg1pow(n::Int)::Float64 = iseven(n) ? 1.0 : -1.0

function _delta_triangle(tj1::Int, tj2::Int, tj3::Int)::BigFloat
    a = div(tj1 + tj2 - tj3, 2)
    b = div(tj1 - tj2 + tj3, 2)
    c = div(-tj1 + tj2 + tj3, 2)
    d = div(tj1 + tj2 + tj3, 2) + 1
    num = BigFloat(factorial(big(a)) * factorial(big(b)) * factorial(big(c)))
    den = BigFloat(factorial(big(d)))
    return sqrt(num / den)
end

"""
    clebsch_gordan(tj1, tm1, tj2, tm2, tJ, tM) -> Float64

Condon-Shortley Clebsch-Gordan coefficient ⟨j1 m1; j2 m2 | J M⟩ in `twice_j` integers.
"""
function clebsch_gordan(tj1::Int, tm1::Int, tj2::Int, tm2::Int, tJ::Int, tM::Int)::Float64
    _is_valid_jm(tj1, tm1) || return 0.0
    _is_valid_jm(tj2, tm2) || return 0.0
    _is_valid_jm(tJ, tM) || return 0.0
    tm1 + tm2 == tM || return 0.0
    triangle_ok(tj1, tj2, tJ) || return 0.0

    # Racah sum over integer k >= 0 with all factorials non-negative
    a1 = div(tj1 + tj2 - tJ, 2)
    a2 = div(tj1 - tm1, 2)
    a3 = div(tj2 + tm2, 2)
    b1 = div(tJ - tj2 + tm1, 2)
    b2 = div(tJ - tj1 - tm2, 2)

    kmin = max(0, -b1, -b2)
    kmax = min(a1, a2, a3)
    kmin <= kmax || return 0.0

    pref_num = BigFloat(tJ + 1) *
               BigFloat(factorial(big(a1))) *
               BigFloat(factorial(big(div(tj1 - tj2 + tJ, 2)))) *
               BigFloat(factorial(big(div(-tj1 + tj2 + tJ, 2)))) *
               BigFloat(factorial(big(a2))) *
               BigFloat(factorial(big(div(tj1 + tm1, 2)))) *
               BigFloat(factorial(big(a3))) *
               BigFloat(factorial(big(div(tj2 - tm2, 2)))) *
               BigFloat(factorial(big(div(tJ + tM, 2)))) *
               BigFloat(factorial(big(div(tJ - tM, 2))))
    pref_den = BigFloat(factorial(big(div(tj1 + tj2 + tJ, 2) + 1)))
    pref = sqrt(pref_num / pref_den)

    acc = BigFloat(0)
    for k in kmin:kmax
        denom = BigFloat(factorial(big(k))) *
                BigFloat(factorial(big(a1 - k))) *
                BigFloat(factorial(big(a2 - k))) *
                BigFloat(factorial(big(a3 - k))) *
                BigFloat(factorial(big(b1 + k))) *
                BigFloat(factorial(big(b2 + k)))
        term = inv(denom)
        acc += iseven(k) ? term : -term
    end
    return Float64(pref * acc)
end

"""
    wigner3j(tj1, tm1, tj2, tm2, tj3, tm3) -> Float64

Wigner 3j symbol computed from `clebsch_gordan`.
"""
function wigner3j(tj1::Int, tm1::Int, tj2::Int, tm2::Int, tj3::Int, tm3::Int)::Float64
    _is_valid_jm(tj3, tm3) || return 0.0
    tm1 + tm2 + tm3 == 0 || return 0.0
    phase_exp = div(tj1 - tj2 - tm3, 2)
    cg = clebsch_gordan(tj1, tm1, tj2, tm2, tj3, -tm3)
    return _neg1pow(phase_exp) * cg / sqrt(Float64(tj3 + 1))
end

"""
    wigner6j(tj1, tj2, tj3, tj4, tj5, tj6) -> Float64

Wigner 6j symbol evaluated via Racah's independent closed-form formula.
"""
function wigner6j(tj1::Int, tj2::Int, tj3::Int, tj4::Int, tj5::Int, tj6::Int)::Float64
    triangle_ok(tj1, tj2, tj3) || return 0.0
    triangle_ok(tj1, tj5, tj6) || return 0.0
    triangle_ok(tj4, tj2, tj6) || return 0.0
    triangle_ok(tj4, tj5, tj3) || return 0.0

    s1 = div(tj1 + tj2 + tj3, 2)
    s2 = div(tj1 + tj5 + tj6, 2)
    s3 = div(tj4 + tj2 + tj6, 2)
    s4 = div(tj4 + tj5 + tj3, 2)

    p1 = div(tj1 + tj2 + tj4 + tj5, 2)
    p2 = div(tj2 + tj3 + tj5 + tj6, 2)
    p3 = div(tj1 + tj3 + tj4 + tj6, 2)

    tmin = max(s1, s2, s3, s4)
    tmax = min(p1, p2, p3)
    tmin <= tmax || return 0.0

    delta_prod = _delta_triangle(tj1, tj2, tj3) *
                 _delta_triangle(tj1, tj5, tj6) *
                 _delta_triangle(tj4, tj2, tj6) *
                 _delta_triangle(tj4, tj5, tj3)

    acc = BigFloat(0)
    for t in tmin:tmax
        num = BigFloat(factorial(big(t + 1)))
        den = BigFloat(factorial(big(t - s1))) *
              BigFloat(factorial(big(t - s2))) *
              BigFloat(factorial(big(t - s3))) *
              BigFloat(factorial(big(t - s4))) *
              BigFloat(factorial(big(p1 - t))) *
              BigFloat(factorial(big(p2 - t))) *
              BigFloat(factorial(big(p3 - t)))
        term = num / den
        acc += iseven(t) ? term : -term
    end
    return Float64(delta_prod * acc)
end

"""
    contract_tetrahedron_network(tj1, tj2, tj3, tj4, tj5, tj6) -> Float64

Explicit 4-vertex, 6-edge tensor contraction of Wigner 3j intertwiners with the
standard metric cap phases `(-1)^(j_k - m_k)`, yielding `{j1 j2 j3; j4 j5 j6}`.
"""
function contract_tetrahedron_network(tj1::Int, tj2::Int, tj3::Int,
                                      tj4::Int, tj5::Int, tj6::Int)::Float64
    total = 0.0
    for tm1 in m_values(tj1), tm2 in m_values(tj2)
        tm3 = -(tm1 + tm2)
        _is_valid_jm(tj3, tm3) || continue
        v1 = wigner3j(tj1, -tm1, tj2, -tm2, tj3, -tm3)
        iszero(v1) && continue
        for tm4 in m_values(tj4)
            tm5 = tm4 - tm3
            _is_valid_jm(tj5, tm5) || continue
            # Vertex (4, 5, 3): (-m4) + m5 + m3 = 0 -> tm5 = tm4 - tm3
            v4 = wigner3j(tj4, -tm4, tj5, tm5, tj3, tm3)
            iszero(v4) && continue
            tm6 = tm5 - tm1
            _is_valid_jm(tj6, tm6) || continue
            # Vertex (1, 5, 6): m1 + (-m5) + m6 = 0 -> tm6 = tm5 - tm1
            v2 = wigner3j(tj1, tm1, tj5, -tm5, tj6, tm6)
            iszero(v2) && continue
            # Vertex (4, 2, 6): m4 + m2 + (-m6) = 0
            v3 = wigner3j(tj4, tm4, tj2, tm2, tj6, -tm6)
            iszero(v3) && continue
            ph_exp = div((tj1 - tm1) + (tj2 - tm2) + (tj3 - tm3) +
                         (tj4 - tm4) + (tj5 - tm5) + (tj6 - tm6), 2)
            total += _neg1pow(ph_exp) * v1 * v2 * v3 * v4
        end
    end
    return total
end

"""
    recoupling_matrix_direct(tj1, tj2, tj3, tJ) -> (j12_list, j23_list, U)

Builds the explicit coupled orthonormal basis states `|((j1 j2) j12, j3) J, M=J⟩` and
`|(j1, (j2 j3) j23) J, M=J⟩` inside the tensor product space of dimension
`(2j1+1)(2j2+1)(2j3+1)` and returns their direct overlap matrix `U[a, b]`.
"""
function recoupling_matrix_direct(tj1::Int, tj2::Int, tj3::Int, tJ::Int)
    m1s = m_values(tj1)
    m2s = m_values(tj2)
    m3s = m_values(tj3)
    d1, d2, d3 = length(m1s), length(m2s), length(m3s)
    tM = tJ

    j12_list = [tj12 for tj12 in abs(tj1 - tj2):2:(tj1 + tj2) if triangle_ok(tj12, tj3, tJ)]
    j23_list = [tj23 for tj23 in abs(tj2 - tj3):2:(tj2 + tj3) if triangle_ok(tj1, tj23, tJ)]

    left_vecs = zeros(Float64, d1 * d2 * d3, length(j12_list))
    right_vecs = zeros(Float64, d1 * d2 * d3, length(j23_list))

    idx(i1, i2, i3) = ((i1 - 1) * d2 + (i2 - 1)) * d3 + i3

    for (col, tj12) in enumerate(j12_list)
        for (i1, tm1) in enumerate(m1s), (i2, tm2) in enumerate(m2s)
            tm12 = tm1 + tm2
            _is_valid_jm(tj12, tm12) || continue
            c1 = clebsch_gordan(tj1, tm1, tj2, tm2, tj12, tm12)
            for (i3, tm3) in enumerate(m3s)
                tm12 + tm3 == tM || continue
                c2 = clebsch_gordan(tj12, tm12, tj3, tm3, tJ, tM)
                left_vecs[idx(i1, i2, i3), col] = c1 * c2
            end
        end
    end

    for (col, tj23) in enumerate(j23_list)
        for (i2, tm2) in enumerate(m2s), (i3, tm3) in enumerate(m3s)
            tm23 = tm2 + tm3
            _is_valid_jm(tj23, tm23) || continue
            c1 = clebsch_gordan(tj2, tm2, tj3, tm3, tj23, tm23)
            for (i1, tm1) in enumerate(m1s)
                tm1 + tm23 == tM || continue
                c2 = clebsch_gordan(tj1, tm1, tj23, tm23, tJ, tM)
                right_vecs[idx(i1, i2, i3), col] = c1 * c2
            end
        end
    end

    return j12_list, j23_list, left_vecs' * right_vecs
end

"""
    su2_generators(tj) -> (Jx, Jy, Jz)

Spin-`j` Hermitian matrices in the `m = j, j-1, ..., -j` basis.
"""
function su2_generators(tj::Int)
    ms = m_values(tj)
    d = length(ms)
    Jz = zeros(ComplexF64, d, d)
    Jp = zeros(ComplexF64, d, d)
    Jm = zeros(ComplexF64, d, d)
    j = tj / 2.0
    for (i, tm) in enumerate(ms)
        m = tm / 2.0
        Jz[i, i] = m
        if i > 1
            # raising m -> m + 1 decreases index i -> i - 1
            Jp[i - 1, i] = sqrt(max(0.0, j * (j + 1) - m * (m + 1)))
        end
        if i < d
            Jm[i + 1, i] = sqrt(max(0.0, j * (j + 1) - m * (m - 1)))
        end
    end
    Jx = 0.5 .* (Jp .+ Jm)
    Jy = (-0.5im) .* (Jp .- Jm)
    return Jx, Jy, Jz
end

"Spin-j representation matrix D^(j)(n_hat, θ) = exp(-i θ n·J)."
function su2_rep_matrix(tj::Int, axis::AbstractVector{<:Real}, theta::Real)
    Jx, Jy, Jz = su2_generators(tj)
    n = Float64.(axis) ./ norm(axis)
    H = n[1] .* Jx .+ n[2] .* Jy .+ n[3] .* Jz
    return exp((-1.0im * Float64(theta)) .* H)
end

"Euler ZYZ representation D^(j)(α, β, γ) = exp(-i α Jz) exp(-i β Jy) exp(-i γ Jz)."
function su2_rep_matrix_angles(tj::Int, alpha::Real, beta::Real, gamma::Real)
    _, Jy, Jz = su2_generators(tj)
    return exp((-1.0im * Float64(alpha)) .* Jz) *
           exp((-1.0im * Float64(beta)) .* Jy) *
           exp((-1.0im * Float64(gamma)) .* Jz)
end

end # module SU2SpinNetwork

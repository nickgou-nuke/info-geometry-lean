# NuclearRecouplingInterface.jl
# Bridges SU2SpinNetwork (J-scheme CG + Wigner 6j recoupling) into
# NuclearGrassmann.ShellModelBitmask FCI with explicit Hermiticity, N, J_z/J^2,
# and interaction-normalization verification gates.

module NuclearRecouplingInterface

using LinearAlgebra

include("SU2SpinNetwork.jl")
include("NuclearGrassmann.jl")

using .SU2SpinNetwork
using .NuclearGrassmann.ShellModelBitmask

export Orbital, build_orbitals, validate_j_scheme,
       decouple_j_to_m_scheme, build_fci_hamiltonian,
       build_full_fock_hamiltonian_and_number,
       build_angular_momentum_operators,
       pandya_transform, direct_j_scheme_blocks

struct Orbital
    shell::Int
    twice_j::Int
    twice_m::Int
end

"""
    build_orbitals(shell_twice_js::AbstractVector{Int}) -> Vector{Orbital}

Constructs the m-scheme single-particle orbital list ordered by shell and descending 2m.
"""
function build_orbitals(shell_twice_js::AbstractVector{Int})
    orbitals = Orbital[]
    sum(tj + 1 for tj in shell_twice_js) <= 64 ||
        throw(ArgumentError("total orbital count exceeds UInt64 bitmask limit (64)"))
    for (s, tj) in enumerate(shell_twice_js)
        tj >= 1 || throw(ArgumentError("fermion shell twice_j must be >= 1"))
        for tm in m_values(tj)
            push!(orbitals, Orbital(s, tj, tm))
        end
    end
    return orbitals
end

@inline _norm_ab(a::Int, b::Int)::Float64 = (a == b ? inv(sqrt(2.0)) : 1.0)
@inline _neg1pow(n::Int)::Float64 = iseven(n) ? 1.0 : -1.0

"""
    validate_j_scheme(shell_twice_js, V_nas_fn; tol=1e-12)

Verifies Pauli exclusion (V^J_{aa,cd} = 0 for odd J), two-body antisymmetric
exchange symmetry V^J_{ba,cd} = (-1)^(j_a + j_b - J + 1) V^J_{ab,cd}, and
Hermiticity V^J_{ab,cd} == conj(V^J_{cd,ab}). Throws AssertionError / DomainError
on violation.
"""
function validate_j_scheme(shell_twice_js::AbstractVector{Int}, V_nas_fn; tol::Float64=1e-12)
    ns = length(shell_twice_js)
    for a in 1:ns, b in 1:ns, c in 1:ns, d in 1:ns
        tja, tjb, tjc, tjd = shell_twice_js[a], shell_twice_js[b], shell_twice_js[c], shell_twice_js[d]
        jmin = max(abs(tja - tjb), abs(tjc - tjd))
        jmax = min(tja + tjb, tjc + tjd)
        for tJ in jmin:2:jmax
            v = V_nas_fn(a, b, c, d, tJ)
            v_herm = conj(V_nas_fn(c, d, a, b, tJ))
            abs(v - v_herm) <= tol ||
                throw(DomainError((a, b, c, d, tJ),
                    "J-scheme matrix element violates Hermiticity: V=$v vs conj(V_T)=$v_herm"))
            if a == b && isodd(div(tJ, 2))
                abs(v) <= tol ||
                    throw(DomainError((a, b, c, d, tJ),
                        "Pauli violation: non-zero identical-shell element for odd J = $(tJ/2)"))
            end
            if c == d && isodd(div(tJ, 2))
                abs(v) <= tol ||
                    throw(DomainError((a, b, c, d, tJ),
                        "Pauli violation: non-zero identical-shell element for odd J = $(tJ/2)"))
            end
            # Check exchange symmetry (-1)^(ja + jb - J + 1) (where ja+jb-J is an integer for J paired with fermion shells)
            ex_ab = div(tja + tjb - tJ, 2) + 1
            v_swap_ab = V_nas_fn(b, a, c, d, tJ)
            abs(v_swap_ab - _neg1pow(ex_ab) * v) <= tol ||
                throw(DomainError((a, b, c, d, tJ),
                    "Exchange symmetry violation on (a,b) swap"))
        end
    end
    return true
end

"""
    decouple_j_to_m_scheme(orbitals, shell_twice_js, V_nas_fn) -> Array{ComplexF64,4}

Maps normalized antisymmetrized J-scheme two-body matrix elements V^J_{ab,cd}
to antisymmetrized m-scheme elements V_{pqrs} for
H_2b = (1/4) sum_{pqrs} V_{pqrs} c_p† c_q† c_s c_r.
"""
function decouple_j_to_m_scheme(orbitals::Vector{Orbital},
                                shell_twice_js::AbstractVector{Int},
                                V_nas_fn)
    validate_j_scheme(shell_twice_js, V_nas_fn)
    M = length(orbitals)
    V = zeros(ComplexF64, M, M, M, M)

    for p in 1:M, q in 1:M, r in 1:M, s in 1:M
        op, oq, or_, os = orbitals[p], orbitals[q], orbitals[r], orbitals[s]
        tMp = op.twice_m + oq.twice_m
        tMr = or_.twice_m + os.twice_m
        tMp == tMr || continue

        tJmin = max(abs(op.twice_j - oq.twice_j), abs(or_.twice_j - os.twice_j), abs(tMp))
        tJmax = min(op.twice_j + oq.twice_j, or_.twice_j + os.twice_j)
        tJmin <= tJmax || continue

        acc = 0.0 + 0.0im
        for tJ in tJmin:2:tJmax
            iseven(op.twice_j + oq.twice_j - tJ) || continue
            iseven(or_.twice_j + os.twice_j - tJ) || continue
            cg1 = clebsch_gordan(op.twice_j, op.twice_m, oq.twice_j, oq.twice_m, tJ, tMp)
            cg2 = clebsch_gordan(or_.twice_j, or_.twice_m, os.twice_j, os.twice_m, tJ, tMr)
            if cg1 != 0.0 && cg2 != 0.0
                acc += cg1 * cg2 * V_nas_fn(op.shell, oq.shell, or_.shell, os.shell, tJ)
            end
        end
        V[p, q, r, s] = acc / (_norm_ab(op.shell, oq.shell) * _norm_ab(or_.shell, os.shell))
    end
    return V
end

"""
    build_fci_hamiltonian(orbitals, eps_shell, V_m, A) -> (basis, H)

Constructs the exact A-particle FCI Hamiltonian matrix in the ShellModelBitmask Slater basis.
"""
function build_fci_hamiltonian(orbitals::Vector{Orbital},
                               eps_shell::AbstractVector{<:Real},
                               V_m::Array{ComplexF64,4},
                               A::Int)
    M = length(orbitals)
    basis = slater_basis(M, A)
    idx_of = Dict{UInt64,Int}(mask => k for (k, mask) in enumerate(basis))
    D = length(basis)
    H = zeros(ComplexF64, D, D)

    for (col, ket) in enumerate(basis)
        # Diagonal single-particle energies ∑_p ε_{shell(p)} c_p† c_p
        e1 = 0.0
        for p in 1:M
            if (ket & (UInt64(1) << (p - 1))) != 0
                e1 += Float64(eps_shell[orbitals[p].shell])
            end
        end
        H[col, col] += e1

        # Two-body interaction (1/4) ∑_{pqrs} V_{pqrs} c_p† c_q† c_s c_r
        for r in 1:M
            (ket & (UInt64(1) << (r - 1))) != 0 || continue
            for s in 1:M
                s == r && continue
                (ket & (UInt64(1) << (s - 1))) != 0 || continue
                for p in 1:M, q in 1:M
                    p == q && continue
                    val = V_m[p, q, r, s]
                    iszero(val) && continue
                    bra, sgn = two_body_interaction(ket, p, q, r, s)
                    sgn == 0 && continue
                    row = idx_of[bra]
                    H[row, col] += 0.25 * Float64(sgn) * val
                end
            end
        end
    end
    return basis, H
end

"""
    build_full_fock_hamiltonian_and_number(orbitals, eps_shell, V_m) -> (H_full, N_op)

Constructs H and total particle-number N on the entire 2^M Fock space (for M ≤ 8)
to test particle-number conservation `[H, N] = 0`.
"""
function build_full_fock_hamiltonian_and_number(orbitals::Vector{Orbital},
                                                eps_shell::AbstractVector{<:Real},
                                                V_m::Array{ComplexF64,4})
    M = length(orbitals)
    M <= 8 || throw(ArgumentError("full 2^M Fock test matrix requires M ≤ 8"))
    D = 1 << M
    H = zeros(ComplexF64, D, D)
    N_op = zeros(ComplexF64, D, D)

    for s_idx in 0:(D - 1)
        ket = UInt64(s_idx)
        col = s_idx + 1
        N_op[col, col] = Float64(count_ones(ket))

        e1 = 0.0
        for p in 1:M
            if (ket & (UInt64(1) << (p - 1))) != 0
                e1 += Float64(eps_shell[orbitals[p].shell])
            end
        end
        H[col, col] += e1

        for r in 1:M, s in 1:M, p in 1:M, q in 1:M
            val = V_m[p, q, r, s]
            iszero(val) && continue
            bra, sgn = two_body_interaction(ket, p, q, r, s)
            sgn == 0 && continue
            H[Int(bra) + 1, col] += 0.25 * Float64(sgn) * val
        end
    end
    return H, N_op
end

"""
    build_angular_momentum_operators(orbitals, A) -> (Jz, Jp, Jm, Jsq)

Builds the exact many-body J_z, J_+, J_-, and J^2 operators on the A-particle
`slater_basis(M, A)` using `ShellModelBitmask.hop_fermion`.
"""
function build_angular_momentum_operators(orbitals::Vector{Orbital}, A::Int)
    M = length(orbitals)
    basis = slater_basis(M, A)
    idx_of = Dict{UInt64,Int}(mask => k for (k, mask) in enumerate(basis))
    D = length(basis)

    Jz = zeros(ComplexF64, D, D)
    Jp = zeros(ComplexF64, D, D)
    Jm = zeros(ComplexF64, D, D)

    # Single-particle raising/lowering maps inside each shell
    orb_index = Dict{Tuple{Int,Int},Int}((o.shell, o.twice_m) => i for (i, o) in enumerate(orbitals))

    for (col, ket) in enumerate(basis)
        mz = 0.0
        for q in 1:M
            if (ket & (UInt64(1) << (q - 1))) != 0
                o = orbitals[q]
                j = o.twice_j / 2.0
                m = o.twice_m / 2.0
                mz += m
                # J_+: c†_{m+1} c_m
                if o.twice_m + 2 <= o.twice_j
                    p = orb_index[(o.shell, o.twice_m + 2)]
                    bra, sgn = hop_fermion(ket, p, q)
                    if sgn != 0
                        Jp[idx_of[bra], col] += Float64(sgn) * sqrt(max(0.0, j * (j + 1) - m * (m + 1)))
                    end
                end
                # J_-: c†_{m-1} c_m
                if o.twice_m - 2 >= -o.twice_j
                    p = orb_index[(o.shell, o.twice_m - 2)]
                    bra, sgn = hop_fermion(ket, p, q)
                    if sgn != 0
                        Jm[idx_of[bra], col] += Float64(sgn) * sqrt(max(0.0, j * (j + 1) - m * (m - 1)))
                    end
                end
            end
        end
        Jz[col, col] = mz
    end

    Jsq = Jz * Jz + 0.5 .* (Jp * Jm + Jm * Jp)
    return Jz, Jp, Jm, Jsq
end

"""
    pandya_transform(tja, tjb, tjc, tjd, tJ_ph, V_unnorm_fn) -> ComplexF64

Evaluates the particle-hole Pandya recoupling coefficient from particle-particle
(unnormalized) matrix elements via `SU2SpinNetwork.wigner6j`:
  V^ph(ab, cd; J') = - sum_J (2J+1) {ja jd J; jc jb J'} V^pp(ad, cb; J).
"""
function pandya_transform(tja::Int, tjb::Int, tjc::Int, tjd::Int, tJ_ph::Int, V_unnorm_fn)
    triangle_ok(tja, tjb, tJ_ph) || return 0.0 + 0.0im
    triangle_ok(tjc, tjd, tJ_ph) || return 0.0 + 0.0im
    jmin = max(abs(tja - tjd), abs(tjc - tjb))
    jmax = min(tja + tjd, tjc + tjb)
    acc = 0.0 + 0.0im
    for tJ in jmin:2:jmax
        w6 = wigner6j(tja, tjd, tJ, tjc, tjb, tJ_ph)
        if w6 != 0.0
            acc -= Float64(tJ + 1) * w6 * V_unnorm_fn(tJ)
        end
    end
    return acc
end

"""
    direct_j_scheme_blocks(shell_twice_js, eps_shell, V_nas_fn) -> Vector{Tuple{Int, Vector{Float64}}}

Directly builds and diagonalizes the small J-coupled NAS two-body Hamiltonian blocks
for all valid J values in an A=2 system, returning `(twice_J, sorted_eigenvalues)`.
"""
function direct_j_scheme_blocks(shell_twice_js::AbstractVector{Int},
                                eps_shell::AbstractVector{<:Real},
                                V_nas_fn)
    ns = length(shell_twice_js)
    max_tj = 2 * maximum(shell_twice_js)
    blocks = Tuple{Int,Vector{Float64}}[]
    for tJ in 0:2:max_tj
        # Canonical pairs (a <= b) allowed at this J
        pairs = Tuple{Int,Int}[]
        for a in 1:ns, b in a:ns
            tja, tjb = shell_twice_js[a], shell_twice_js[b]
            triangle_ok(tja, tjb, tJ) || continue
            if a == b && isodd(div(tJ, 2))
                continue
            end
            push!(pairs, (a, b))
        end
        isempty(pairs) && continue
        K = length(pairs)
        Hblock = zeros(ComplexF64, K, K)
        for (i, (a, b)) in enumerate(pairs), (j, (c, d)) in enumerate(pairs)
            Hblock[i, j] = V_nas_fn(a, b, c, d, tJ)
            if i == j
                Hblock[i, j] += Float64(eps_shell[a] + eps_shell[b])
            end
        end
        vals = sort(real.(eigvals(Hermitian(Hblock))))
        push!(blocks, (tJ, vals))
    end
    return blocks
end

end # module NuclearRecouplingInterface

# Ge64JUN45EngineInterface.jl
# Isotope-specific 64Ge JUN45 (56Ni core, p3/2 f5/2 p1/2 g9/2) CAR Hamiltonian,
# combinatorial sector counter, KSHELL .snt parser/writer, sparse M-scheme CI builder,
# and overlap-aware Soloviev / Feshbach collective eigenproblem interface.
#
# Lean contract: InfoGeometry.Physics.NuclearGe64JUN45CARHamiltonian

module Ge64JUN45EngineInterface

using LinearAlgebra
using SparseArrays

include("NuclearRecouplingInterface.jl")
using .NuclearRecouplingInterface
using .NuclearRecouplingInterface.SU2SpinNetwork
using .NuclearRecouplingInterface.NuclearGrassmann.ShellModelBitmask

export JUN45OrbitalSpec, JUN45_VALENCE_SUBSHELLS, JUN45_SPE_MEV, JUN45_A_REF, JUN45_MASS_EXP,
       SntInteraction,
       jun45_mass_scale, kshell_to_bigstick_scale,
       count_m_parity_dimensions, jun45_valence_orbitals,
       parse_snt, write_snt,
       build_m_parity_basis, build_sparse_m_scheme_hamiltonian,
       apply_sparse_hamiltonian, build_car_scattering_hamiltonian,
       fock_scattering_matrix, fock_collective_pair_ops,
       collective_pair_commutator_residual,
       solve_overlap_eigenproblem, feshbach_effective_hamiltonian,
       effective_transition_strength

struct JUN45OrbitalSpec
    name::Symbol
    n::Int
    l::Int
    twice_j::Int
    spe_mev::Float64
end

const JUN45_A_REF = 58.0
const JUN45_MASS_EXP = -0.3

const JUN45_VALENCE_SUBSHELLS = JUN45OrbitalSpec[
    JUN45OrbitalSpec(:p3_2, 1, 1, 3, -9.82800),
    JUN45OrbitalSpec(:f5_2, 0, 3, 5, -8.70870),
    JUN45OrbitalSpec(:p1_2, 1, 1, 1, -7.83880),
    JUN45OrbitalSpec(:g9_2, 0, 4, 9, -6.26170),
]

const JUN45_SPE_MEV = Float64[s.spe_mev for s in JUN45_VALENCE_SUBSHELLS]

"""
    jun45_mass_scale(A; A_ref = 58.0, power = -0.3) -> Float64

KSHELL mass scaling `(A / A_ref)^power` applied to two-body matrix elements.
"""
function jun45_mass_scale(A::Real; A_ref::Real=JUN45_A_REF, power::Real=JUN45_MASS_EXP)::Float64
    A > 0 || throw(ArgumentError("A must be positive"))
    A_ref > 0 || throw(ArgumentError("A_ref must be positive"))
    return Float64((Float64(A) / Float64(A_ref)) ^ Float64(power))
end

"""
    kshell_to_bigstick_scale(A, A_ref, p_kshell) -> (scale_factor, bigstick_exponent)

Converts KSHELL scaling `(A / A_ref)^p_kshell` to BIGSTICK convention
`(A_ref / A)^p_bigstick` with `p_bigstick = -p_kshell`, preventing sign inversion
or double-scaling during cross-engine export.
"""
function kshell_to_bigstick_scale(A::Real, A_ref::Real, p_kshell::Real)
    sf = jun45_mass_scale(A; A_ref=A_ref, power=p_kshell)
    p_bigstick = -Float64(p_kshell)
    sf_check = (Float64(A_ref) / Float64(A)) ^ p_bigstick
    abs(sf - sf_check) <= 1e-13 * max(1.0, abs(sf)) ||
        error("internal mass-scaling conversion mismatch: $sf vs $sf_check")
    return (scale_factor = sf, bigstick_exponent = p_bigstick)
end

function _single_species_dp(subshells::AbstractVector{JUN45OrbitalSpec}, A_occ::Int)
    # dp[k+1] is Dict{Tuple{Int,Int}, BigInt} mapping (twice_M, parity_sign) => count
    dp = [Dict{Tuple{Int,Int}, BigInt}() for _ in 0:A_occ]
    dp[1][(0, 1)] = big(1)
    for sh in subshells
        par_orb = iseven(sh.l) ? 1 : -1
        for tm in m_values(sh.twice_j)
            for occ in (A_occ - 1):-1:0
                isempty(dp[occ + 1]) && continue
                dst = dp[occ + 2]
                for ((m_cur, p_cur), cnt) in dp[occ + 1]
                    key = (m_cur + tm, p_cur * par_orb)
                    dst[key] = get(dst, key, big(0)) + cnt
                end
            end
        end
    end
    return dp[A_occ + 1]
end

"""
    count_m_parity_dimensions(subshells, Z_val, N_val)

Exact combinatorial `BigInt` count of Slater determinants in each `(twice_M, parity)` block,
plus `total_unconstrained`, `pos_parity_M0`, and `neg_parity_M0`.
"""
function count_m_parity_dimensions(subshells::AbstractVector{JUN45OrbitalSpec}, Z_val::Int, N_val::Int)
    dp_p = _single_species_dp(subshells, Z_val)
    dp_n = _single_species_dp(subshells, N_val)
    table = Dict{Tuple{Int,Int}, BigInt}()
    for ((mp, pp), cp) in dp_p, ((mn, pn), cn) in dp_n
        key = (mp + mn, pp * pn)
        table[key] = get(table, key, big(0)) + cp * cn
    end
    total = sum(values(table); init=big(0))
    return (
        total_unconstrained = total,
        pos_parity_M0 = get(table, (0, 1), big(0)),
        neg_parity_M0 = get(table, (0, -1), big(0)),
        blocks = table,
    )
end

"""
    jun45_valence_orbitals(subshells = JUN45_VALENCE_SUBSHELLS)

Builds the single-particle m-scheme list `(orbitals, species, l_of_shell, shell_twice_js, spe)`
ordering all proton orbitals first, then all neutron orbitals.
"""
function jun45_valence_orbitals(subshells::AbstractVector{JUN45OrbitalSpec}=JUN45_VALENCE_SUBSHELLS)
    ns = length(subshells)
    shell_twice_js = vcat(Int[s.twice_j for s in subshells], Int[s.twice_j for s in subshells])
    shell_ls = vcat(Int[s.l for s in subshells], Int[s.l for s in subshells])
    shell_ns = vcat(Int[s.n for s in subshells], Int[s.n for s in subshells])
    shell_tz = vcat(fill(-1, ns), fill(1, ns))
    spe = vcat(Float64[s.spe_mev for s in subshells], Float64[s.spe_mev for s in subshells])
    orbitals = build_orbitals(shell_twice_js)
    species = Symbol[orbitals[k].shell <= ns ? :proton : :neutron for k in 1:length(orbitals)]
    return (
        orbitals = orbitals,
        species = species,
        shell_twice_js = shell_twice_js,
        shell_ls = shell_ls,
        shell_ns = shell_ns,
        shell_tz = shell_tz,
        spe = spe,
    )
end

struct SntInteraction
    n_p_orb::Int
    n_n_orb::Int
    z_core::Int
    n_core::Int
    shell_n::Vector{Int}
    shell_l::Vector{Int}
    shell_twice_j::Vector{Int}
    shell_tz::Vector{Int}
    obme::Matrix{Float64}
    mass_method::Int
    a_ref::Float64
    mass_power::Float64
    tbme::Vector{Tuple{Int,Int,Int,Int,Int,Float64}}  # (a, b, c, d, J, V^J_unscaled)
end

function _clean_snt_lines(text::AbstractString)
    lines = String[]
    for raw in eachline(IOBuffer(text))
        stripped = strip(first(split(raw, '!'; limit=2)))
        isempty(stripped) || push!(lines, stripped)
    end
    return lines
end

"""
    parse_snt(text) -> SntInteraction

Parses KSHELL `.snt` format (proton-neutron shell list, 1-body OBMEs, mass-scaling parameters,
and 2-body J-coupled matrix elements `(a, b, c, d, J, V)`).
"""
function parse_snt(text::AbstractString)::SntInteraction
    lines = _clean_snt_lines(text)
    idx = 1
    hdr = split(lines[idx]); idx += 1
    length(hdr) >= 4 || throw(ArgumentError("expected 4 integers in .snt orbital header"))
    np = parse(Int, hdr[1])
    nn = parse(Int, hdr[2])
    zc = parse(Int, hdr[3])
    nc = parse(Int, hdr[4])
    n_orb = np + nn

    shell_n = zeros(Int, n_orb)
    shell_l = zeros(Int, n_orb)
    shell_tj = zeros(Int, n_orb)
    shell_tz = zeros(Int, n_orb)
    for _ in 1:n_orb
        parts = split(lines[idx]); idx += 1
        k = parse(Int, parts[1])
        shell_n[k] = parse(Int, parts[2])
        shell_l[k] = parse(Int, parts[3])
        shell_tj[k] = parse(Int, parts[4])
        shell_tz[k] = parse(Int, parts[5])
    end

    ob_hdr = split(lines[idx]); idx += 1
    n_ob = parse(Int, ob_hdr[1])
    obme = zeros(Float64, n_orb, n_orb)
    for _ in 1:n_ob
        parts = split(lines[idx]); idx += 1
        a = parse(Int, parts[1])
        b = parse(Int, parts[2])
        val = parse(Float64, parts[3])
        obme[a, b] = val
        if a != b && obme[b, a] == 0.0
            obme[b, a] = val
        end
    end

    tb_hdr = split(lines[idx]); idx += 1
    n_tb = parse(Int, tb_hdr[1])
    mass_method = parse(Int, tb_hdr[2])
    a_ref = length(tb_hdr) >= 3 ? parse(Float64, tb_hdr[3]) : JUN45_A_REF
    mass_power = length(tb_hdr) >= 4 ? parse(Float64, tb_hdr[4]) : 0.0

    tbme = Vector{Tuple{Int,Int,Int,Int,Int,Float64}}(undef, n_tb)
    for k in 1:n_tb
        parts = split(lines[idx]); idx += 1
        a = parse(Int, parts[1])
        b = parse(Int, parts[2])
        c = parse(Int, parts[3])
        d = parse(Int, parts[4])
        J = parse(Int, parts[5])
        v = parse(Float64, parts[6])
        tbme[k] = (a, b, c, d, J, v)
    end
    return SntInteraction(np, nn, zc, nc, shell_n, shell_l, shell_tj, shell_tz,
                          obme, mass_method, a_ref, mass_power, tbme)
end

"""
    write_snt(spec::SntInteraction) -> String

Serializes a `SntInteraction` in canonical KSHELL `.snt` ASCII format.
"""
function write_snt(spec::SntInteraction)::String
    io = IOBuffer()
    println(io, "! KSHELL .snt exported by Ge64JUN45EngineInterface")
    println(io, "$(spec.n_p_orb) $(spec.n_n_orb) $(spec.z_core) $(spec.n_core)")
    n_orb = spec.n_p_orb + spec.n_n_orb
    for k in 1:n_orb
        println(io, " $k  $(spec.shell_n[k])  $(spec.shell_l[k])  $(spec.shell_twice_j[k])  $(spec.shell_tz[k])")
    end
    ob_entries = Tuple{Int,Int,Float64}[]
    for a in 1:n_orb, b in a:n_orb
        val = spec.obme[a, b]
        if a == b || val != 0.0
            push!(ob_entries, (a, b, val))
        end
    end
    println(io, "$(length(ob_entries)) 0")
    for (a, b, val) in ob_entries
        println(io, " $a $b $(val)")
    end
    println(io, "$(length(spec.tbme)) $(spec.mass_method) $(spec.a_ref) $(spec.mass_power)")
    for (a, b, c, d, J, val) in spec.tbme
        println(io, " $a $b $c $d $J $(val)")
    end
    return String(take!(io))
end

@inline _neg1pow(n::Int)::Float64 = iseven(n) ? 1.0 : -1.0

"""
    snt_to_m_scheme(spec, A_mass; enforce_pauli=true) -> (orbitals, obme_m, V_m)

Builds the m-scheme single-particle matrix `obme_m` and antisymmetrized 4-index two-body
array `V_m[p, q, r, s]` (scaled by `(A_mass / spec.a_ref)^spec.mass_power` if `mass_method == 1`)
from a KSHELL `SntInteraction`.
"""
function snt_to_m_scheme(spec::SntInteraction, A_mass::Real)
    scale = spec.mass_method == 1 ? jun45_mass_scale(A_mass; A_ref=spec.a_ref, power=spec.mass_power) : 1.0
    orbitals = build_orbitals(spec.shell_twice_j)
    M = length(orbitals)
    obme_m = zeros(ComplexF64, M, M)
    for p in 1:M, q in 1:M
        op, oq = orbitals[p], orbitals[q]
        if op.twice_j == oq.twice_j && op.twice_m == oq.twice_m
            obme_m[p, q] = spec.obme[op.shell, oq.shell]
        end
    end

    # Populate symmetric J-scheme lookup respecting antisymmetry & Hermiticity
    vdict = Dict{NTuple{5,Int}, Float64}()
    for (a, b, c, d, J, raw_v) in spec.tbme
        tJ = 2 * J
        val = scale * raw_v
        tja, tjb, tjc, tjd = spec.shell_twice_j[a], spec.shell_twice_j[b], spec.shell_twice_j[c], spec.shell_twice_j[d]
        ex_ab = div(tja + tjb - tJ, 2) + 1
        ex_cd = div(tjc + tjd - tJ, 2) + 1
        sab = _neg1pow(ex_ab)
        scd = _neg1pow(ex_cd)
        entries = (
            ((a, b, c, d, tJ), val),
            ((b, a, c, d, tJ), sab * val),
            ((a, b, d, c, tJ), scd * val),
            ((b, a, d, c, tJ), sab * scd * val),
            ((c, d, a, b, tJ), val),
            ((d, c, a, b, tJ), scd * val),
            ((c, d, b, a, tJ), sab * val),
            ((d, c, b, a, tJ), sab * scd * val),
        )
        for (k, vv) in entries
            if !haskey(vdict, k)
                vdict[k] = vv
            end
        end
    end
    V_nas_fn = (a, b, c, d, tJ) -> ComplexF64(get(vdict, (a, b, c, d, tJ), 0.0), 0.0)
    V_m = decouple_j_to_m_scheme(orbitals, spec.shell_twice_j, V_nas_fn)
    return orbitals, obme_m, V_m
end

"""
    build_m_parity_basis(orbitals, shell_ls, n_p_shells, Z_val, N_val, target_twoM, target_parity)

Constructs the sorted `UInt64` bitmask Slater basis for fixed `(Z_val, N_val, 2M, π)`.
Proton orbitals are assumed to have `shell <= n_p_shells` (indices `1:Mp`) and neutron
orbitals `shell > n_p_shells` (indices `(Mp+1):M`).
"""
function build_m_parity_basis(orbitals::Vector{Orbital},
                              shell_ls::AbstractVector{Int},
                              n_p_shells::Int,
                              Z_val::Int,
                              N_val::Int,
                              target_twoM::Int,
                              target_parity::Int)
    (target_parity == 1 || target_parity == -1) ||
        throw(ArgumentError("target_parity must be +1 or -1"))
    p_indices = findall(o -> o.shell <= n_p_shells, orbitals)
    n_indices = findall(o -> o.shell > n_p_shells, orbitals)
    Mp = length(p_indices)
    Mn = length(n_indices)
    # Require contiguous proton-then-neutron ordering as built by jun45_valence_orbitals / build_orbitals
    p_indices == collect(1:Mp) || throw(ArgumentError("proton orbitals must precede neutron orbitals"))
    n_indices == collect((Mp + 1):(Mp + Mn)) || throw(ArgumentError("neutron orbitals must follow proton orbitals"))

    p_basis = slater_basis(Mp, Z_val)
    n_basis = slater_basis(Mn, N_val)

    # Precompute 2M and parity for each single-species determinant
    p_meta = [(mask,
               sum(orbitals[k].twice_m for k in 1:Mp if (mask & (UInt64(1) << (k - 1))) != 0; init=0),
               iseven(sum(shell_ls[orbitals[k].shell] for k in 1:Mp if (mask & (UInt64(1) << (k - 1))) != 0; init=0)) ? 1 : -1)
              for mask in p_basis]
    n_meta = [(mask,
               sum(orbitals[Mp + k].twice_m for k in 1:Mn if (mask & (UInt64(1) << (k - 1))) != 0; init=0),
               iseven(sum(shell_ls[orbitals[Mp + k].shell] for k in 1:Mn if (mask & (UInt64(1) << (k - 1))) != 0; init=0)) ? 1 : -1)
              for mask in n_basis]

    n_by_key = Dict{Tuple{Int,Int}, Vector{UInt64}}()
    for (nmask, tm, par) in n_meta
        push!(get!(n_by_key, (tm, par), UInt64[]), nmask)
    end

    basis = UInt64[]
    for (pmask, tm_p, par_p) in p_meta
        req = (target_twoM - tm_p, target_parity * par_p)
        haskey(n_by_key, req) || continue
        for nmask in n_by_key[req]
            push!(basis, pmask | (nmask << Mp))
        end
    end
    sort!(basis)
    return basis
end

"""
    build_sparse_m_scheme_hamiltonian(basis, obme_m, V_m) -> SparseMatrixCSC{ComplexF64, Int}

Constructs the sparse M-scheme CI Hamiltonian matrix in a given bitmask `basis` using
`hop_fermion` for 1-body OBMEs and `two_body_interaction` for 2-body TBMEs.
"""
function build_sparse_m_scheme_hamiltonian(basis::Vector{UInt64},
                                           obme_m::AbstractMatrix{<:Number},
                                           V_m::Array{ComplexF64,4})
    M = size(obme_m, 1)
    D = length(basis)
    idx_of = Dict{UInt64,Int}(mask => k for (k, mask) in enumerate(basis))
    rows = Int[]
    cols = Int[]
    vals = ComplexF64[]

    nz_ob = [(p, q, ComplexF64(obme_m[p, q])) for p in 1:M, q in 1:M if obme_m[p, q] != 0]
    nz_tb = [(p, q, r, s, V_m[p, q, r, s]) for p in 1:M, q in 1:M, r in 1:M, s in 1:M
             if p != q && r != s && V_m[p, q, r, s] != 0]

    for (col, ket) in enumerate(basis)
        accum = Dict{Int,ComplexF64}()
        for (p, q, tval) in nz_ob
            bra, sgn = hop_fermion(ket, p, q)
            sgn == 0 && continue
            row = get(idx_of, bra, 0)
            row == 0 && continue
            accum[row] = get(accum, row, 0.0 + 0.0im) + Float64(sgn) * tval
        end
        for (p, q, r, s, vval) in nz_tb
            bra, sgn = two_body_interaction(ket, p, q, r, s)
            sgn == 0 && continue
            row = get(idx_of, bra, 0)
            row == 0 && continue
            accum[row] = get(accum, row, 0.0 + 0.0im) + 0.25 * Float64(sgn) * vval
        end
        for (row, val) in accum
            if val != 0
                push!(rows, row)
                push!(cols, col)
                push!(vals, val)
            end
        end
    end
    return sparse(rows, cols, vals, D, D)
end

"""
    apply_sparse_hamiltonian(H, v)

Matrix-free / sparse matrix-vector action matching the M-scheme Slater Hamiltonian.
"""
apply_sparse_hamiltonian(H::SparseMatrixCSC, v::AbstractVector) = H * v

"""
    fock_scattering_matrix(M, i, j) -> Matrix{ComplexF64}

Full `2^M × 2^M` Fock-space matrix of `D_{ij} = c_i† c_j` in ascending UInt64 bitmask order `0:(2^M-1)`.
"""
function fock_scattering_matrix(M::Int, i::Int, j::Int)
    D = 1 << M
    mat = zeros(ComplexF64, D, D)
    for idx in 0:(D - 1)
        ket = UInt64(idx)
        bra, sgn = hop_fermion(ket, i, j)
        if sgn != 0
            mat[Int(bra) + 1, idx + 1] += Float64(sgn)
        end
    end
    return mat
end

"""
    build_car_scattering_hamiltonian(obme_m, V_m) -> Matrix{ComplexF64}

Constructs `H` on the full `2^M` Fock space literally from the CAR quadratic scattering identity
`H = ∑ t_{ij} D_{ij} + (1/4) ∑ V_{ijkl} (D_{ik} D_{jl} - δ_{kj} D_{il})`
(Lean theorem `microscopicCARHamiltonian_eq_scattering_quadratic`).
"""
function build_car_scattering_hamiltonian(obme_m::AbstractMatrix{<:Number},
                                          V_m::Array{ComplexF64,4})
    M = size(obme_m, 1)
    M <= 9 || throw(ArgumentError("full 2^M CAR matrix construction limited to M ≤ 9"))
    D = 1 << M
    D_op = [fock_scattering_matrix(M, i, j) for i in 1:M, j in 1:M]
    H = zeros(ComplexF64, D, D)
    for i in 1:M, j in 1:M
        val = ComplexF64(obme_m[i, j])
        val == 0 || (H .+= val .* D_op[i, j])
    end
    for i in 1:M, j in 1:M, k in 1:M, l in 1:M
        val = V_m[i, j, k, l]
        val == 0 && continue
        term = D_op[i, k] * D_op[j, l]
        if k == j
            term .-= D_op[i, l]
        end
        H .+= (0.25 * val) .* term
    end
    return H
end

"""
    fock_collective_pair_ops(F::AbstractMatrix) -> (B, Bdag)

Full `2^M × 2^M` Fock-space collective antisymmetric pair operators
`B† = (1/2) ∑ F_{ij} c_i† c_j†` and `B = (1/2) ∑ conj(F_{ij}) c_j c_i`.
"""
function fock_collective_pair_ops(F::AbstractMatrix{<:Number})
    M = size(F, 1)
    size(F, 2) == M || throw(DimensionMismatch("F must be square"))
    norm(F + transpose(F)) <= 1e-12 * max(1.0, norm(F)) ||
        throw(ArgumentError("F must be antisymmetric (Fᵀ = -F)"))
    M <= 8 || throw(ArgumentError("full 2^M Fock collective check limited to M ≤ 8"))
    D = 1 << M
    B = zeros(ComplexF64, D, D)
    Bdag = zeros(ComplexF64, D, D)
    for idx in 0:(D - 1)
        ket = UInt64(idx)
        for i in 1:M, j in 1:M
            fij = ComplexF64(F[i, j])
            fij == 0 && continue
            # c_i† c_j† |ket⟩
            s1, sg1 = create(ket, j)
            if sg1 != 0
                s2, sg2 = create(s1, i)
                if sg2 != 0
                    Bdag[Int(s2) + 1, idx + 1] += 0.5 * fij * Float64(sg1 * sg2)
                end
            end
            # c_j c_i |ket⟩
            t1, tg1 = annihilate(ket, i)
            if tg1 != 0
                t2, tg2 = annihilate(t1, j)
                if tg2 != 0
                    B[Int(t2) + 1, idx + 1] += 0.5 * conj(fij) * Float64(tg1 * tg2)
                end
            end
        end
    end
    return B, Bdag
end

"""
    collective_pair_commutator_residual(Fμ, Fν) -> Float64

Verifies Lean theorem `collectivePair_commutator` in the full `2^M` Fock representation:
returns Frobenius norm of `[B_μ, B_ν†] - ((1/2) tr(F_μᴴ F_ν) I - ∑ (F_ν F_μᴴ)_{ij} D_{ij})`.
"""
function collective_pair_commutator_residual(Fμ::AbstractMatrix{<:Number}, Fν::AbstractMatrix{<:Number})::Float64
    M = size(Fμ, 1)
    size(Fμ) == size(Fν) || throw(DimensionMismatch("Fμ and Fν must have same size"))
    Bμ, _ = fock_collective_pair_ops(Fμ)
    _, Bνdag = fock_collective_pair_ops(Fν)
    lhs = Bμ * Bνdag - Bνdag * Bμ

    K = ComplexF64.(Fν) * ComplexF64.(Fμ)'
    tr_val = 0.5 * tr(ComplexF64.(Fμ)' * ComplexF64.(Fν))
    D = 1 << M
    rhs = tr_val * Matrix{ComplexF64}(I, D, D)
    for i in 1:M, j in 1:M
        K[i, j] == 0 && continue
        rhs .-= K[i, j] .* fock_scattering_matrix(M, i, j)
    end
    return norm(lhs - rhs)
end

"""
    solve_overlap_eigenproblem(H, B; tol = 1e-12)

Eliminates zero/near-zero overlap vectors (`ker G = ker B`) via eigendecomposition of
`G = B' * B`, forms the orthonormal whitening matrix `X = U_r * Diagonal(d .^ (-0.5))`
satisfying `X' * G * X ≈ I`, solves the whitened Hermitian eigenproblem
`H_tilde = X' * (B' * H * B) * X`, and returns `(evals, y_vecs, lifted_vecs, G, H_conf, X, whitening_err, gen_residuals)`.
"""
function solve_overlap_eigenproblem(H::AbstractMatrix{<:Number},
                                    B::AbstractMatrix{<:Number};
                                    tol::Float64=1e-12)
    G = Hermitian(B' * B)
    H_conf = Hermitian(B' * H * B)
    F = eigen(G)
    scale = max(1.0, maximum(abs.(F.values)))
    keep = findall(v -> v > tol * scale, F.values)
    Ur = F.vectors[:, keep]
    dr = F.values[keep]
    X = Ur * Diagonal(dr .^ (-0.5))
    whitening_err = isempty(keep) ? 0.0 : norm(X' * Matrix(G) * X - I)

    H_tilde = Hermitian(X' * Matrix(H_conf) * X)
    sol = eigen(H_tilde)
    y_vecs = sol.vectors
    lifted = X * y_vecs
    gen_res = Float64[norm(Matrix(H_conf) * lifted[:, k] - sol.values[k] * Matrix(G) * lifted[:, k])
                      for k in 1:length(sol.values)]
    return (
        eigenvalues = sol.values,
        whitened_vectors = y_vecs,
        generalized_vectors = lifted,
        rank = length(keep),
        overlap_matrix = Matrix(G),
        projected_hamiltonian = Matrix(H_conf),
        whitening_map = X,
        whitening_error = whitening_err,
        generalized_residuals = gen_res,
    )
end

"""
    feshbach_effective_hamiltonian(H, P_idx, Q_idx, E) -> Matrix{ComplexF64}

Computes the Feshbach effective Hamiltonian `H_eff(E) = H_PP + H_PQ * (E * I - H_QQ)^(-1) * H_QP`.
"""
function feshbach_effective_hamiltonian(H::AbstractMatrix{<:Number},
                                        P_idx::AbstractVector{Int},
                                        Q_idx::AbstractVector{Int},
                                        E::Real)
    H_PP = Matrix{ComplexF64}(H[P_idx, P_idx])
    H_PQ = Matrix{ComplexF64}(H[P_idx, Q_idx])
    H_QP = Matrix{ComplexF64}(H[Q_idx, P_idx])
    H_QQ = Matrix{ComplexF64}(H[Q_idx, Q_idx])
    res_mat = Matrix{ComplexF64}(Float64(E) * I - H_QQ)
    abs(det(res_mat)) > 1e-13 || throw(SingularException(1))
    return H_PP + H_PQ * (res_mat \ H_QP)
end

"""
    effective_transition_strength(O, Omega_i, Omega_f, x_i, x_f)

Evaluates both the direct full-space normalized transition strength
`|⟨Ω_f x_f / ‖Ω_f x_f‖, O (Ω_i x_i / ‖Ω_i x_i‖)⟩|^2` and the effective-operator strength
`|⟨x_f, O_eff x_i⟩|^2 / (⟨x_f, G_f x_f⟩ ⟨x_i, G_i x_i⟩)` (Lean `normalized_transition_strength`).
"""
function effective_transition_strength(O::AbstractMatrix{<:Number},
                                       Omega_i::AbstractMatrix{<:Number},
                                       Omega_f::AbstractMatrix{<:Number},
                                       x_i::AbstractVector{<:Number},
                                       x_f::AbstractVector{<:Number})
    psi_i = Omega_i * x_i
    psi_f = Omega_f * x_f
    direct_amp = dot(psi_f / norm(psi_f), O * (psi_i / norm(psi_i)))
    O_eff = Omega_f' * O * Omega_i
    G_i = Omega_i' * Omega_i
    G_f = Omega_f' * Omega_f
    eff_num = abs2(dot(x_f, O_eff * x_i))
    norm_denom = real(dot(x_f, G_f * x_f)) * real(dot(x_i, G_i * x_i))
    return (
        direct_strength = abs2(direct_amp),
        effective_strength = eff_num / norm_denom,
        residual = abs(abs2(direct_amp) - eff_num / norm_denom),
    )
end

end # module Ge64JUN45EngineInterface

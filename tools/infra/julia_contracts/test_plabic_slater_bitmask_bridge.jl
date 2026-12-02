# test_plabic_slater_bitmask_bridge.jl
# Cross-checks PlabicSlater.slater_amplitudes (boundary matrix -> Plücker minors)
# against explicit second-quantized Fock creation operators from
# NuclearGrassmann.ShellModelBitmask (without editing either existing file).

using Test
using LinearAlgebra
using Random

include("PlabicSlater.jl")
include("NuclearGrassmann.jl")

using .PlabicSlater
using .NuclearGrassmann.ShellModelBitmask

Random.seed!(20261202)

"""
    slater_from_create(C::AbstractMatrix{T}) -> Dict{UInt64, T}

Independently constructs row_1(C) ∧ ... ∧ row_k(C) by applying linear combinations
of Fock creation operators `∑_j C[a, j] c_j†` to the vacuum `|0⟩` using
`ShellModelBitmask.create`, strictly right-to-left (`a = k` down to `1`).
"""
function slater_from_create(C::AbstractMatrix{T}) where {T<:Number}
    k, n = size(C)
    n <= 64 || throw(ArgumentError("UInt64 bitmask supports at most 64 orbitals"))
    k <= n || throw(DimensionMismatch("more occupied orbitals than modes"))

    state = Dict{UInt64,T}(UInt64(0) => one(T))
    for a in k:-1:1
        next_state = Dict{UInt64,T}()
        for (mask, amp) in state
            iszero(amp) && continue
            for j in 1:n
                c_aj = C[a, j]
                iszero(c_aj) && continue
                new_mask, sgn = create(mask, j)
                sgn == 0 && continue
                coeff = convert(T, amp * c_aj * sgn)
                next_state[new_mask] = get(next_state, new_mask, zero(T)) + coeff
            end
        end
        state = next_state
    end
    for mask in slater_basis(n, k)
        get!(state, mask, zero(T))
    end
    return state
end

"Explicit Gr(2,4) positive boundary measurement matrix from PlabicBoundaryMeasurement.lean."
boundary_measurement_24(t1, t2, t3, t4) = [1.0 t1 0.0 -t4; 0.0 t2 1.0 t3]

"Column bridge shear corresponding to PlabicBoundaryMeasurement.addBridge."
function add_bridge(C::AbstractMatrix, i::Int, j::Int, t)
    C2 = copy(float.(C))
    C2[:, i] .+= t .* C2[:, j]
    return C2
end

@testset "Stage 1: Plabic boundary matrix -> Plücker minors -> ShellModelBitmask Slater state" begin
    @testset "Gr(2,4) positive boundary matrix exact values & positivity" begin
        t1, t2, t3, t4 = 1.5, 2.25, 0.75, 3.5
        C = boundary_measurement_24(t1, t2, t3, t4)
        amp_pl = slater_amplitudes(C)
        amp_fock = slater_from_create(C)
        basis = slater_basis(4, 2)

        @test Set(keys(amp_pl)) == Set(basis)
        @test Set(keys(amp_fock)) == Set(basis)
        for m in basis
            @test amp_pl[m] ≈ amp_fock[m] atol=1e-13
            @test amp_pl[m] > 0.0
        end

        # Exact Plücker minor formulas verified in Lean (plucker_01..plucker_23)
        @test amp_pl[0x03] ≈ t2
        @test amp_pl[0x05] ≈ 1.0
        @test amp_pl[0x09] ≈ t3
        @test amp_pl[0x06] ≈ t1
        @test amp_pl[0x0a] ≈ t1 * t3 + t2 * t4
        @test amp_pl[0x0c] ≈ t4

        # 3-term Plücker identity Δ_02 Δ_13 = Δ_01 Δ_23 + Δ_03 Δ_12
        @test amp_pl[0x05] * amp_pl[0x0a] ≈ amp_pl[0x03] * amp_pl[0x0c] + amp_pl[0x09] * amp_pl[0x06]

        # Cauchy-Binet identity
        @test sum(abs2(amp_pl[m]) for m in basis) ≈ det(C * C')
        @test slater_norm2(C) ≈ det(C * C')

        # Unipotent column bridge addBridge(C, 2, 1, t)
        C_br = add_bridge(C, 2, 1, 0.8)
        amp_br = slater_amplitudes(C_br)
        amp_br_fock = slater_from_create(C_br)
        for m in basis
            @test amp_br[m] ≈ amp_br_fock[m] atol=1e-13
        end
        # Disjoint columns (1,3) unchanged; target column (1,2) shifted by 0.8 * Δ_{1,1} = 0;
        # (2,3) shifted by 0.8 * Δ_{1,3}
        @test amp_br[0x05] ≈ amp_pl[0x05]
        @test amp_br[0x06] ≈ amp_pl[0x06] + 0.8 * amp_pl[0x05]
    end

    @testset "Exact Plücker–Fock sign & value match across (k, n) and fields" begin
        for (k, n) in [(0, 4), (1, 4), (2, 4), (2, 5), (3, 5), (3, 6), (4, 6)]
            basis = slater_basis(n, k)
            for T in (Float64, ComplexF64)
                C = randn(T, k, n)
                amp_pl = slater_amplitudes(C)
                amp_fock = slater_from_create(C)
                @test Set(keys(amp_pl)) == Set(basis)
                @test Set(keys(amp_fock)) == Set(basis)
                for m in basis
                    @test amp_pl[m] ≈ amp_fock[m] atol=1e-12
                end
                if k > 0
                    G = randn(T, k, k)
                    amp_GC = slater_amplitudes(G * C)
                    amp_GC_fock = slater_from_create(G * C)
                    for m in basis
                        @test amp_GC[m] ≈ det(G) * amp_pl[m] atol=1e-11
                        @test amp_GC[m] ≈ amp_GC_fock[m] atol=1e-11
                    end
                    @test sum(abs2(amp_pl[m]) for m in basis) ≈ real(det(C * C')) atol=1e-11
                end
            end
        end

        # Exact Rational{Int} match against exact Fock creation
        Cr = Rational{Int}[1 2 -1 0; 0 3 1 2; 2 -1 0 1]
        amp_r_pl = slater_amplitudes(Cr)
        amp_r_fock = slater_from_create(Cr)
        for m in slater_basis(4, 3)
            @test amp_r_pl[m] == amp_r_fock[m]
        end
    end
end

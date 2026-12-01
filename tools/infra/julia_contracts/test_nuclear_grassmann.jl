# test_nuclear_grassmann.jl
# Cross-checks NuclearGrassmann.jl against brute-force Fock-space linear algebra and the
# Lean contracts of InfoGeometry.Canonical.FermionicSlaterBitmaskCARBridge.

using Test
using LinearAlgebra
using Random
include("NuclearGrassmann.jl")
using .NuclearGrassmann.CollectiveRotor
using .NuclearGrassmann.ShellModelBitmask
using .NuclearGrassmann.HeavyGrassmannian

Random.seed!(20261201)

"Dense Fock-space annihilation matrices (basis index = mask + 1)."
function fock_annihilators(M)
    D = 1 << M
    C = [zeros(Float64, D, D) for _ in 1:M]
    for k in 1:M, s in 0:(D - 1)
        t, f = annihilate(UInt64(s), k)
        f != 0 && (C[k][Int(t) + 1, s + 1] = f)
    end
    return C
end

randskew(M; T = Float64) = (A = randn(T, M, M); (A - transpose(A)) / 2)

function thouless_vector(Z, C)
    M = length(C); D = size(C[1], 1)
    P = zeros(eltype(Z), D, D)
    for i in 1:M, j in 1:M
        P .+= (Z[i, j] / 2) .* (C[i]' * C[j]')
    end
    v = zeros(eltype(Z), D); v[1] = 1
    ψ = copy(v); term = copy(v)
    for k in 1:M                       # P is nilpotent: exp(P) is a finite sum
        term = P * term / k
        ψ .+= term
    end
    return ψ
end

@testset "Tier 1: collective rotor" begin
    t = ChiralTripod([1.0, 0, 0], [0, 1.0, 0], [0, 0, 1.0])
    @test chiral_volume(t) ≈ 1.0
    @test chiral_volume(ChiralTripod(t.jn, t.jp, t.Rcore)) ≈ -1.0
    t_rand = ChiralTripod(randn(3), randn(3), randn(3))
    @test chiral_volume(t_rand) ≈ dot(t_rand.jp, cross(t_rand.jn, t_rand.Rcore))
    @test chiral_volume(ChiralTripod(t_rand.jn, t_rand.jp, t_rand.Rcore)) ≈ -chiral_volume(t_rand)
    v = randn(3)
    w = plane_rotor_rotate(v, 1, 2, π / 2)
    @test w ≈ [-v[2], v[1], v[3]]
    θ = 0.37
    R = [cos(θ) -sin(θ) 0; sin(θ) cos(θ) 0; 0 0 1]
    @test plane_rotor_rotate(v, 1, 2, θ) ≈ R * v
    @test norm(plane_rotor_rotate(v, 2, 3, 1.1)) ≈ norm(v)
end

@testset "Tier 2: Slater basis by Gosper enumeration" begin
    for M in 0:10, A in 0:M
        ref = [UInt64(s) for s in 0:((1 << M) - 1) if count_ones(s) == A]
        @test slater_basis(M, A) == ref
    end
    @test length(slater_basis(64, 1)) == 64
    @test length(slater_basis(64, 63)) == 64
    @test length(slater_basis(64, 2)) == binomial(64, 2)
    @test slater_basis(64, 64) == [typemax(UInt64)]
    @test all(count_ones.(slater_basis(40, 3)) .== 3)
    @test_throws ArgumentError slater_basis(65, 1)
    @test_throws ArgumentError slater_basis(64, 32)
end

@testset "Lean contract: CAR and particle/hole projectors (bitmask operators)" begin
    M = 5
    C = fock_annihilators(M)
    D = 1 << M
    Id = Matrix{Float64}(I, D, D)
    for i in 1:M, j in 1:M
        @test C[i] * C[j]' + C[j]' * C[i] ≈ (i == j ? Id : zeros(D, D))
        @test norm(C[i] * C[j] + C[j] * C[i]) == 0
    end
    for k in 1:M                       # car_number_hole_idempotents
        N = C[k]' * C[k]; Nh = C[k] * C[k]'
        @test N * N ≈ N
        @test Nh * Nh ≈ Nh
        @test N + Nh ≈ Id
        @test norm(N * Nh) == 0
        @test norm(Nh * N) == 0
    end
end

@testset "Tier 2: one- and two-body bitmask actions match operator products" begin
    M = 6
    C = fock_annihilators(M)
    D = 1 << M
    for _ in 1:400
        s = rand(0:(D - 1)); p, q, r, t = rand(1:M, 4)
        e = zeros(D); e[s + 1] = 1
        # one body
        ref1 = C[p]' * C[q] * e
        n1, f1 = hop_fermion(UInt64(s), p, q)
        out1 = zeros(D); f1 != 0 && (out1[Int(n1) + 1] = f1)
        @test out1 ≈ ref1
        # two body c_p† c_q† c_t c_r, including q == r
        ref2 = C[p]' * C[q]' * C[t] * C[r] * e
        n2, f2 = two_body_interaction(UInt64(s), p, q, r, t)
        out2 = zeros(D); f2 != 0 && (out2[Int(n2) + 1] = f2)
        @test out2 ≈ ref2
    end
end

@testset "Tier 3: Pfaffian" begin
    @test pfaffian([0.0 2.5; -2.5 0.0]) ≈ 2.5
    @test pfaffian(zeros(3, 3)) == 0
    for n in 2:2:10, T in (Float64, ComplexF64)
        A = randskew(n; T = T)
        @test pfaffian(A)^2 ≈ det(A)
    end
    # sign: Pf of block-diagonal J ⊕ ... ⊕ J is +1; swapping two rows/cols flips it
    J = [0.0 1.0; -1.0 0.0]
    B = cat(J, J, J; dims = (1, 2))
    @test pfaffian(B) ≈ 1.0
    P = Matrix{Float64}(I, 6, 6)[[2, 1, 3, 4, 5, 6], :]
    @test pfaffian(P * B * P') ≈ -1.0
end

@testset "Tier 3: Thouless overlaps vs brute force" begin
    for M in 2:6, T in (Float64, ComplexF64)
        C = fock_annihilators(M)
        Z1 = 0.6 * randskew(M; T = T); Z2 = 0.6 * randskew(M; T = T)
        ψ1 = thouless_vector(Z1, C); ψ2 = thouless_vector(Z2, C)
        brute = dot(ψ1, ψ2)
        s1, s2 = ThoulessState(Z1), ThoulessState(Z2)
        @test thouless_overlap(s1, s2) ≈ brute
        @test thouless_overlap_squared(s1, s2) ≈ brute^2
    end
end

@testset "Lean contract: HFB densities and generalized-density idempotency" begin
    for M in 2:6, T in (Float64, ComplexF64)
        C = fock_annihilators(M)
        Z = 0.7 * randskew(M; T = T)
        ψ = thouless_vector(Z, C); ψ ./= norm(ψ)
        ρb = [dot(ψ, C[j]' * C[i] * ψ) for i in 1:M, j in 1:M]
        κb = [dot(ψ, C[j] * C[i] * ψ) for i in 1:M, j in 1:M]
        ρ, κ = hfb_densities(ThoulessState(Z))
        @test ρ ≈ ρb
        @test κ ≈ κb
        # hfbDensity_idempotent_iff (right-hand side) and its left-hand side
        @test ρ - ρ * ρ ≈ -(κ * conj.(κ))
        @test ρ * κ ≈ κ * conj.(ρ)
        R = generalized_density(ρ, κ)
        @test R * R ≈ R
    end
end

println("NuclearGrassmann: all brute-force and Lean-contract checks passed.")

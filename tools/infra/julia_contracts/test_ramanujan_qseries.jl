using Test
include("RamanujanQSeries.jl")
using .RamanujanQSeries

@testset "Ramanujan Eisenstein q-series" begin
    τ = ComplexF64(0.37, 1.1)
    coarse = ramanujan_residuals(τ; terms=8, precision=192)
    fine = ramanujan_residuals(τ; terms=20, precision=192)

    @test all(isfinite, values(coarse))
    @test all(isfinite, values(fine))
    @test fine.E₂ < coarse.E₂
    @test fine.E₄ < coarse.E₄
    @test fine.E₆ < coarse.E₆
    @test maximum(values(fine)) < big"1e-45"

    @test_throws ArgumentError ramanujan_qseries(0.4 + 0.0im)
    @test_throws ArgumentError ramanujan_qseries(0.4 + 1.0im; terms=-1)
end

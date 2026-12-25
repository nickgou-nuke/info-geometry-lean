module RamanujanQSeries

export ramanujan_qseries, ramanujan_residuals

"""
    ramanujan_qseries(τ; terms=40, precision=256)

Evaluate truncated q-expansions of the normalized Eisenstein series
`E₂`, `E₄`, and `E₆`, their normalized derivatives `q d/dq`, and the three
Ramanujan differential residuals.  For finite `terms`, these are numerical
approximations; the Lean theorem concerns the analytic series themselves.
"""
function ramanujan_qseries(τ; terms::Integer=40, precision::Integer=256)
    terms ≥ 0 || throw(ArgumentError("terms must be nonnegative"))
    precision ≥ 64 || throw(ArgumentError("precision must be at least 64 bits"))

    return setprecision(BigFloat, precision) do
        τb = Complex{BigFloat}(BigFloat(real(τ)), BigFloat(imag(τ)))
        imag(τb) > 0 || throw(ArgumentError("τ must lie in the upper half-plane"))
        q = exp(2 * big(pi) * Complex{BigFloat}(0, 1) * τb)

        E₂ = one(q)
        E₄ = one(q)
        E₆ = one(q)
        DE₂ = zero(q)
        DE₄ = zero(q)
        DE₆ = zero(q)
        qⁿ = one(q)

        for n in 1:terms
            qⁿ *= q
            σ₁ = sum(BigInt(d) for d in 1:n if n % d == 0)
            σ₃ = sum(BigInt(d)^3 for d in 1:n if n % d == 0)
            σ₅ = sum(BigInt(d)^5 for d in 1:n if n % d == 0)

            c₂ = -24 * σ₁
            c₄ = 240 * σ₃
            c₆ = -504 * σ₅
            E₂ += c₂ * qⁿ
            E₄ += c₄ * qⁿ
            E₆ += c₆ * qⁿ
            DE₂ += n * c₂ * qⁿ
            DE₄ += n * c₄ * qⁿ
            DE₆ += n * c₆ * qⁿ
        end

        residuals = (
            E₂ = DE₂ - (E₂^2 - E₄) / 12,
            E₄ = DE₄ - (E₂ * E₄ - E₆) / 3,
            E₆ = DE₆ - (E₂ * E₆ - E₄^2) / 2,
        )
        return (; τ=τb, q, terms, E₂, E₄, E₆, DE₂, DE₄, DE₆, residuals)
    end
end

"Return absolute residuals for the three Ramanujan differential equations."
function ramanujan_residuals(τ; terms::Integer=40, precision::Integer=256)
    values = ramanujan_qseries(τ; terms, precision)
    return map(abs, values.residuals)
end

end # module RamanujanQSeries

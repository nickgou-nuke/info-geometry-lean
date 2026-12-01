module ChakravalaGA

using Grassmann

export blade_mul, wedge_mul, normalized_versor_sandwich,
       normalized_rotor_sandwich

"""
    blade_mul(a, b)

Return the Grassmann.jl geometric (Clifford) product. The operand manifold
carries the metric/signature; this routine intentionally does not infer a
metric from integer bitmasks.
"""
blade_mul(a::Grassmann.TensorAlgebra, b::Grassmann.TensorAlgebra) = a * b

"""Exterior product, kept distinct from the metric-dependent geometric product."""
wedge_mul(a::Grassmann.TensorAlgebra, b::Grassmann.TensorAlgebra) = a ∧ b

"""
    normalized_versor_sandwich(x, versor; atol=0)

Evaluate Grassmann.jl's `x ⊘ versor` sandwich and divide by the scalar norm
`scalar(reverse(versor) * versor)`. This makes the scale normalization explicit;
it does not establish that `versor` is even, invertible, or represents a
particular physical symmetry. Callers must supply an appropriate versor.
"""
function normalized_versor_sandwich(x::Grassmann.TensorAlgebra,
                                    versor::Grassmann.TensorAlgebra;
                                    atol::Real=0)
    reverse_product = reverse(versor) * versor
    norm = Grassmann.scalar(reverse_product)
    remainder = reverse_product - norm
    isapprox(remainder, zero(remainder); atol=atol, rtol=0) ||
        throw(ArgumentError("reverse(versor) * versor is not scalar"))
    norm_value = Grassmann.value(norm)
    isapprox(norm_value, zero(norm_value); atol=atol, rtol=0) &&
        throw(DomainError(norm_value, "versor has zero scalar reverse-norm"))
    return (x ⊘ versor) / norm
end

"""
    normalized_rotor_sandwich(rotor, x; atol=0)

Evaluate Grassmann.jl's traditional `rotor >>> x` sandwich and divide by the
scalar reverse-norm. The order matches the package convention
`rotor * x * clifford(rotor)`; callers remain responsible for supplying an
appropriate even, invertible rotor.
"""
function normalized_rotor_sandwich(rotor::Grassmann.TensorAlgebra,
                                   x::Grassmann.TensorAlgebra;
                                   atol::Real=0)
    reverse_product = reverse(rotor) * rotor
    norm = Grassmann.scalar(reverse_product)
    remainder = reverse_product - norm
    isapprox(remainder, zero(remainder); atol=atol, rtol=0) ||
        throw(ArgumentError("reverse(rotor) * rotor is not scalar"))
    norm_value = Grassmann.value(norm)
    isapprox(norm_value, zero(norm_value); atol=atol, rtol=0) &&
        throw(DomainError(norm_value, "rotor has zero scalar reverse-norm"))
    return (rotor >>> x) / norm
end

end # module ChakravalaGA

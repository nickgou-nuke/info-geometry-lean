# Chakravala finite Clifford adapter prototype

This isolated Julia project adapts Grassmann.jl's finite-dimensional multivectors
for exploratory Clifford calculations. `blade_mul` is the package's
metric-dependent geometric product; `wedge_mul` is the exterior product. The
algebra manifold carries its own signature, so a bitmask-only exterior product
is not presented as a general Clifford product.

`normalized_versor_sandwich(x, r)` computes Grassmann.jl's `x ⊘ r`, and
`normalized_rotor_sandwich(r, x)` computes `r >>> x`. Each checks that
`reverse(r) * r` is scalar and nonzero, then divides by that scalar. The
normalizations are scale-invariant for tested rotors, but neither helper proves
that an input represents a Spin/Pin symmetry. `⊘` and `>>>` use different
package-defined action conventions; check orientation/order against the target
application before use.

Run the prototype tests from the repository root:

```bash
julia --project=tools/infra/julia_contracts/chakravala \
  tools/infra/julia_contracts/chakravala/test_chakravala.jl
```

The tests exercise signature-sensitive products in a small `Cl(1,2)` example,
finite `Cl(5,5)` and `Cl(3,3)` signatures, finite `Cl(n+1,1)` signatures for
`n = 1,…,5`, and scale-normalized `⊘` and `>>>` rotor actions. They are Julia
runtime tests, not Lean proof checks, an extraction/refinement theorem, a nuclear
Fock-space implementation, or an analytic/geometric-calculus validation.
DirectSum.jl is used as the Grassmann.jl basis/algebra dependency. Grassmann.jl
itself depends on Leibniz.jl; no separate Cartan.jl mesh/grid prototype has been
added. Such a discretization would need its own chain complex, boundary
operators, and consistency/convergence checks.

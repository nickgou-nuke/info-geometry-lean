# Quantum clock and detector mathematics

This note records the repository-owned Lean claims for the clock-interference,
bosonic-exchange, and finite-counting layers. It separates existing formal
owners from the new owners and states their actual mathematical scope.

## Proper-time clock interference

The clock model is owned by
[`QuantumProperTimeHamiltonian.lean`](../lean/InfoGeometry/Quantum/QuantumProperTimeHamiltonian.lean).
It uses the explicit carrier `Fin 2 × Fin 2 → ℂ`, a two-path/two-level
internal state, a diagonal unitary evolution, and the partial trace over the
internal clock. For the initially balanced state, `evolved_reducedPath_entries`
proves that both path populations are `1/2` and that the squared modulus of
the off-diagonal coherence is

\[
|\rho_{01}|^2=\frac14\cos^2\!\left(\frac{(\omega_1-\omega_0)(\tau_1-\tau_0)}2\right).
\]

The added theorem `evolved_path_visibility_squared` expresses this as the
normalized squared path visibility `4 * Complex.normSq ρ₀₁`. Its two boundary
theorems establish zero visibility when the internal proper-time phase gap is
`π`, and unit visibility again when it is `2π`. Thus unit visibility at one
time does not imply a zero proper-time difference. The existing purity theorem
also shows that the COW mass phase does not affect the reduced path purity;
the Rindler specialization substitutes the lapse owned by
`RindlerLapseCalculus`.

These are finite-dimensional unitary and partial-trace calculations with
proper times supplied as parameters. They do not quantize the background
metric or derive the proper times from a dynamical spacetime model.

## Bosonic two-mode exchange

[`BosonicModeExchange.lean`](../lean/InfoGeometry/Physics/BosonicModeExchange.lean)
uses the repository's `PhononRPA` carrier and its supplied CCR. The core CCR
owner was extracted to
[`NuclearPhononRPAAlgebraCore.lean`](../lean/InfoGeometry/Physics/NuclearPhononRPAAlgebraCore.lean)
so this result does not depend on unrelated quasiparticle declarations in the
combined nuclear owner.

For distinct modes, `modeTransfer rpa i j = Qdag i * Q j`. The proved laws give
the destination/source number weights `+1` and `-1`, conservation of total
two-mode occupation under symmetric exchange, and

\[
[H_0,H_{\rm ex}]
=g(\omega_i-\omega_j)(Q_i^\dagger Q_j-Q_j^\dagger Q_i).
\]

At equal mode frequencies this commutator is zero. These are algebraic
identities in an associative ring with the declared CCR. They do not construct
a Hilbert adjoint, analytic time evolution, or a detector transition rate.

## Finite counting statistics and loss

[`CountingStatistics.lean`](../lean/InfoGeometry/Probability/CountingStatistics.lean)
represents a finite count law by a real probability-generating polynomial and
models independent loss by substitution with `1 - η + η z`. It proves that
the first and second factorial moments scale by `η` and `η²`, respectively,
and hence that their normalized ratio is invariant for nonzero transmissivity
and nonzero input mean.

For a number state with `n` quanta, the owner gives the explicit finite
binomial-loss outcome weights, proves their nonnegativity for `0 ≤ η ≤ 1` and
their normalization, identifies their generating polynomial, and derives its
first two factorial moments. It also proves the finite classical intensity
bound `g² ≥ 1`, the number-state formula `g² = 1 - 1/n < 1` for `n ≥ 1`, and a
coherent-signal-plus-thermal-occupancy moment identity whose output ratio is
strictly greater than one when both contributions are positive. That last
identity is an algebraic moment model, not a derivation of thermal field
statistics.

An explicit pair of distinct count polynomials has equal normalization, mean,
and second factorial moment but unequal third factorial moment. Therefore the
mean and normalized second correlation alone do not identify a finite count
distribution.

## Validation and limits

Lean checks establish the propositions at the types declared in these owners.
The clock claims are about the supplied finite-dimensional evolution, the
exchange claims are conditional on the supplied RPA relations, and the loss
claims are about finite polynomial generating functions. They do not establish
graviton detection, field quantization from detector observations, or
statistical performance for a physical experiment.

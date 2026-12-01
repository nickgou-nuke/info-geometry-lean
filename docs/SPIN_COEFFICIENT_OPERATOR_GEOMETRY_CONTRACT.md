# Spin-coefficient operator geometry: theorem contract

Status: implementation published in draft PR #488; native acceptance is not
yet recorded. The normal staged proof gate passed for the initial four-owner
checkpoint. The additional nonzero coefficient consumer is under verification.

## Intake and baseline

The source is the user attachment `Pasted text(20261201-135448).txt`, received
on 2026-12-01. It combines Newman--Penrose equations, an interpretation in
terms of a twelve-node causal order, and proposed consequences. The attachment
is retained in the task workspace. Its SHA256 is
`44500b41e98e23dde8ad731c287434d4e4ce5cef58d045e7898f3cbdab25de32`.

The implementation starts from published upstream main
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. It is independent of draft PR #480.
Lean remains `v4.34.1` and Mathlib remains
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Existing owners and missing implications

| Existing owner | Actual result | Extension under construction |
| --- | --- | --- |
| `Geometry.NewmanPenroseNullTetrad` | A complex-bilinear Lorentz form, normalized null tetrad, genuine basis, conjugation, and coordinate reconstruction | The residual spin-boost action on that exact carrier, preservation of its form, basis weights, and compatibility with the real conjugation |
| `Twistor.PenroseMinkowskiTetradDyadBridge` | Explicit real Minkowski embedding, complex Pauli soldering, and rank-one spinor dyads | Reuse as interpretation context; avoid importing its unrelated projector closure into the focused tetrad owner |
| `Geometry.AssociativeGaugeConnection` | Native endomorphism connections, a Leibniz law, and exact inhomogeneous gauge transport | Integer-weight gauge characters and weighted connection covariance on commutative coefficient algebras |
| `OperatorAlgebra.DerivationDifferentialForms`, `DerivationGaugeTransport`, `DerivationRightLogarithmicForm` | Noncommuting derivation directions, the bracket correction to curvature, Bianchi, gauge covariance, and an ordered logarithmic cocycle | Reuse as existing authority; no duplicate frame-curvature calculus is proposed |
| `OperatorAlgebra.OperatorRiccatiRowChart` | A division-free ordered first derivative of a normalized row chart | An actual analytic negative right logarithmic derivative, its derivative, and the two-way Riccati/second-order equivalence on the invertible chart |

The new weighted connection owner uses the existing per-direction
`AssociativeGaugeConnection` interface. Its coefficient algebra is explicitly
commutative, as appropriate for scalar sections. The represented differential
operators need not commute. The independent optical change-of-variables
theorem retains arbitrary noncommutative Banach-algebra multiplication.

## Intended native statements

1. Construct spin-boost transformations as genuine linear equivalences on the
   existing NP carrier. Prove preservation of the actual bilinear form and
   compatibility with complex conjugation for the physical dyad subgroup.
2. Construct integer characters `(u,v) ↦ u^p v^q` on units. Derive their
   logarithmic derivative and the weighted connection transformation law;
   obtain covariance by the existing gauge-intertwining theorem. Include the
   additional multiplicative factor when the derivative direction itself is
   rescaled. The connection convention is `D + a`; matching the attachment's
   transverse notation requires `a = -beta` and `b = -conj alpha`.
3. For a twice differentiable curve `Y` in a complete real normed algebra,
   at a point where `Y` is a unit, define the actual expression
   `P = -(deriv Y) * Ring.inverse Y`. Derive `P'` in the displayed order and
   prove `P' = P*P + Q` if and only if `Y'' = -Q*Y`, under the exact local
   differentiability hypotheses. Include a full-matrix consumer.

## Independent consumers

`Geometry.SpinBoostWeightedConnectionConsumer` uses Mathlib's native
`DualNumber ℝ` and the real-linear Leibniz derivation
`D(a + b epsilon) = b epsilon`. The derivative is nonzero and the explicitly
constructed unit `u(a) = 1 + a epsilon` has inverse `1 - a epsilon`.
Weights `(2,-1)` on `u(1),u(3)` produce a connection correction equal to
`epsilon`, and the covariance theorem evaluates to the same nonzero value.
This checks a negative weight and an actual inhomogeneous gauge term.

`OperatorAlgebra.OperatorRiccatiMatrixConsumer` uses the full native real
`2 × 2` matrix algebra with its operator norm. For
`Y(t) = I + t E01 + t^2 E10`, it derives the first and second derivatives,
checks invertibility at zero, invokes the optical theorem with `Q = -2 E10`,
and proves that `P(0) = -E01` does not commute with `Q`.

The five owners are imported by `InfoGeometry.All`. The maintained focused
checker selects their exact eight-module repository import closure and does
not establish whole-aggregator acceptance.

## Conventions and boundaries

The existing NP form is twice the complexified `(-,+,+,+)` form. Its normalized
pairs are `ell·n = -1` and `m·mbar = 1`, opposite to the attachment's convention.
No sign convention is silently changed. The complex transverse null vectors
are not four independent real Lorentz-null vectors. Real `2 × 2` determinant
geometry has split signature and is not substituted for Lorentz signature.

Preservation of null inner products alone does not reduce the entire frame
group to the spin-boost torus. The torus is the subgroup preserving the chosen
null directions and conjugation convention. This change constructs that
action without asserting an exhaustive classification of its stabilizer.

The transverse derivative rescales by `lambda / conj lambda`. Consequently,
the attachment's displayed raw gauge defect is missing this prefactor on its
right side. The rescaled connection theorem retains this factor explicitly.

The matrix Riccati identity is local on an invertible chart. It neither
constructs a global optical solution nor proves a caustic theorem. In the
attachment's scalar convention `rho' = rho^2`, negative initial `rho` does
not imply future blow-up. The elementary solution has a future pole for
positive initial `rho`.

The supplied finite causal graph can organize claims but cannot imply the
Einstein equations, Goldberg--Sachs, peeling, Bondi mass loss, or a BMS
classification. Those analytic and geometric conclusions remain outside
this change. Weighted algebraic covariance does not by itself construct the
global GHP bundle, spherical eth operator, or spin-weighted harmonics.

The attachment's compact asymptotic Bianchi coefficient `4-k` does not match
the three displayed equations in Newman and Penrose's article: the
coefficients there are `3-k` for `k = 0,1,2`. A Bondi mass/news formula also
requires fixed measure, news, retarded-time, and normalization conventions.

## Sources

- E. T. Newman and R. Penrose, [Spin-coefficient formalism](https://www.scholarpedia.org/article/Spin-coefficient_formalism),
  Scholarpedia 4(6):7445 (2009), doi:10.4249/scholarpedia.7445. Equations
  (1)--(2), (54)--(55), and (58)--(61) are the convention and optical references.
- The repository owners named above are the authority for reused Lean
  declarations and their exact hypotheses.

## Acceptance

Native compilation, independent consumer examples, declaration enumeration,
transitive axiom checks, semantic review, and the normal staged proof gate
will be recorded separately. No finite algebraic theorem will be reported as
a global spacetime result. Only `propext`, `Classical.choice`, and `Quot.sound`
are permitted transitive foundational axioms.

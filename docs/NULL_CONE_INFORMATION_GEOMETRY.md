# Null-cone information geometry: theorem contract and scope

Source: V. Chandrasekaran, *An algebraic quantization of gravity from the null cone*,
[arXiv:2611.34924v1](https://arxiv.org/abs/2611.34924v1).
This contract selects four concrete mathematical consequences of the source's
formulas. It does not formalize the complete paper or its physical construction.

Base revision: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
Environment: Lean `v4.34.1`, Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

## 1. Positive screen matrices and the Fisher pullback

Owner: `InfoGeometry.Geometry.NullConeScreenFisher`.
Carrier: native `Matrix (Fin 2) (Fin 2) ℝ`, with both off-diagonal entries retained.

For `y > 0`, the chart is

\[
Q(x,y)=y^{-1}\begin{pmatrix}1&x\\x&x^2+y^2\end{pmatrix}.
\]

The targets are native positive definiteness, determinant one, a certified
two-sided inverse equal to `Matrix.inv`, and an actual `HasFDerivAt` calculation.
The existing owner `Architecture.MatrixSymmetricConeFisherRao` defines
`fisherRaoMetric S_inv U V = (1/2) * trace (S_inv * U * S_inv * V)`.
The new pullback is

\[
g_Q(DQ\,u,DQ\,v)=(u_xv_x+u_yv_y)/y^2.
\]

The actual coordinate change `(z₁,z₂) ↦ (z₂, exp (-z₁))` gives
`u₁v₁ + exp (2*z₁)*u₂v₂`, matching equation (4.21).
The algebraic inverse and pullback identities only require `y ≠ 0`; the
positive-cone interpretation requires `y > 0` and is automatic in the log chart.
There is no asserted global quotient identification or statistical score integral.

## 2. Weighted energy, focusing, and the clock functional

Owner: `InfoGeometry.Analysis.NullConeFocusing`.
Carrier: actual real curves, Mathlib derivatives, and Bochner interval integrals.
The energy is

\[
E(s)=z_1'(s)^2+e^{2z_1(s)}z_2'(s)^2,
\quad \Xi(v)=\frac14\int_\epsilon^v sE(s)\,ds,
\quad C=r\int_\epsilon^1e^{\Xi(v)}\,dv.
\]

The energy is linked directly to the native matrix Fisher pullback, evaluated
on the actual coordinate derivatives. `HasDerivAt` hypotheses identify specified
velocity fields with those derivatives. Continuity of the energy supplies
integrability and the fundamental theorem of calculus for the focusing primitive.
The targets are nonnegativity, monotonicity, energy comparison, the bound
`r*(1-ε) ≤ C` for `0 ≤ ε ≤ 1` and `0 ≤ r`, and equality for zero actual
coordinate derivatives. The factor `1/4` agrees with (3.26c): its contraction
is twice the metric energy because the matrix metric contains `1/2`.

The native integral is total; the lemmas establishing comparison and clock
lower bounds explicitly require continuity to ensure genuine integrability.
These formulas do not themselves derive Raychaudhuri evolution from a
Lorentzian metric. That geometric reduction, caustics, and quantum clock-domain
estimates remain outside this formalization.

## 3. Compression on the genuine range and the CCR obstruction

Owner: `InfoGeometry.Canonical.ClockCompression`.
First carrier: any associative unital ring, with an idempotent `p`.
The imported `Core.PeirceCompressionDefect.compression_mul_defect` gives

\[
[pxp,pyp]=p[x,y]p-px(1-p)yp+py(1-p)xp.
\]

Second carrier: `Module.End K E`, over a field of characteristic zero.
`compressionOnRange P X` is an actual endomorphism of `LinearMap.range P`.
If `[X,Y]=c I`, `P²=P`, `P ≠ 0`, `c ≠ 0`, and `range P` is finite-dimensional,
the two ordered excursions cannot be equal, and hence cannot both vanish.
The proof transports the scalar commutator to the actual range and applies
`Canonical.FiniteDimensionalCCRNoGo.commutator_ne_scalar_smul_one` there.
The ambient space is unrestricted and may be infinite-dimensional.

This is the algebra behind the intermediate-state term in appendix C,
equation (C.21). It does not construct a spectral clock projection or resolve
domains of unbounded operators. Idempotence is an explicit structural hypothesis.

## 4. Real area Gibbs states and the actual modular logarithm

Owner: `InfoGeometry.Canonical.AreaGibbsModular`.
Carrier: the full real matrix algebra on any finite nonempty index type.
For a self-adjoint matrix `A` and any real `β`, the reused
`Thermo.RealMatrixGibbs.density` constructs

\[
\rho_A=e^{-\beta A}/Z_A,\qquad Z_A=\operatorname{Tr}(e^{-\beta A}).
\]

Its strict positivity, trace normalization, and actual CFC logarithm are reused,
not postulated as fields. The entropy identity is
`S = β * Tr (ρ_A A) + log Z_A`.

The existing `Canonical.MatrixRelativeModular` convention is
`Δ(ρ,σ) X = σ X ρ⁻¹`. Its native positive supermatrix and native CFC logarithm
give, for independently chosen self-adjoint `A,B`,

\[
(\log\Delta_{\rho_A,\rho_B})X
=-\gamma BX+\beta XA+(\log Z_A-\log Z_B)X.
\]

For the same state the partition terms cancel on the entire matrix carrier:

\[
(\log\Delta_\rho)X=-\beta[A,X],\qquad
\log\Delta_\rho=-\beta(I\otimes A-A^T\otimes I).
\]

Exponentiating that supermatrix gives the actual modular operator. No common
eigenbasis or commutation assumption on `A,B,X` is introduced. The physical
substitution `β = 1/(4Gℏ)` recovers the finite-dimensional algebraic content of
(5.39) and (5.50); constructing gravitational area, a continuum local algebra,
imaginary-time modular automorphisms, or a type III limit remains separate.

## Validation

Independent source review passed, and the independent execution review accepted
this **limited scope** on 2026-11-29. The standalone checker exited zero under
the pinned Lean and Mathlib versions above. Its 26-module repository closure
contains the four mathematical owners, their combined audit companion, and
21 unchanged dependencies. All five new modules compiled afresh. Reused
dependency artifacts were bound to their original successful compiler commands,
exact source bytes, full logs, recursive fingerprints, and artifact hashes.

| Mathematical owner | Theorem statements | Audited declarations |
| --- | ---: | ---: |
| `Geometry.NullConeScreenFisher` | 24 | 45 |
| `Analysis.NullConeFocusing` | 25 | 36 |
| `Canonical.ClockCompression` | 11 | 18 |
| `Canonical.AreaGibbsModular` | 11 | 23 |
| **Total** | **71** | **122** |

There are also 12 explicit definitions and one matrix type abbreviation.
The declaration counts include generated helpers and private declarations;
they are not additional theorem counts. Both completed native audits produced
the same complete declaration/axiom set. Its transitive axioms are exactly
`propext`, `Classical.choice`, and `Quot.sound`. The audits rejected unsafe and
partial declarations and any other axiom. The four fresh mathematical-owner
compiler logs contain no warnings or errors. The reused dependency logs
contain 22 existing style/deprecation warnings and no compilation failures.

The strict source screener and adversarial refuter passed. The semantic
heuristic reported six nonblocking warnings on helper/definitional equations;
these were reviewed separately from the substantive theorem contracts.
The independent execution review checked all 26 source/artifact records,
101 recorded command-log hashes, input hashes, and eight native dependency
records. Source bytes and native dependency provenance were checked before
and after the completed run.

The audit enumerates the complete native kernel-name set owned by each
selected legacy-style module, including generated and private declarations.
It uses the native constant-name and auxiliary-name tables, canonical ownership,
and actual kernel-map membership. Missing metadata, duplicate audit targets, and unsupported module formats
cause failure. A separate source review checked this enumeration
against the pinned Lean import implementation.

To reproduce the scoped verification, select the pinned `lean` and `lake` on
`PATH`, prepare Mathlib and its manifest-pinned native package checkouts, and run:

```sh
python3 tools/quality/check_null_cone.py --output .lake/null-cone-verification
```

The runner writes source hashes, dependency provenance, compiler commands,
complete logs, artifact hashes, declaration records, and a final status report.
It uses direct Lean compilation; root Lake target options and the exhaustive
`InfoGeometry.All` aggregator are outside that verification scope.

### Root-package build limitation

The normal locked root build was attempted with:

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Canonical.ClockCompression
```

It exited **1** during dependency loading, before theorem compilation:

```text
error: Stacks: configuration file not found: external_refs/Stacks/lakefile.toml
```

The root manifest requires that path dependency, whose configuration is absent
in this workspace. Further root-package validation remains unverified after
that failure. The new audit import is wired into `InfoGeometry.All`, but
exhaustive aggregator/root-package acceptance is not established. The PR's
publication-gate result is recorded separately in its description. Dependency
pins, root Lake configuration, and existing quality gates are unchanged.

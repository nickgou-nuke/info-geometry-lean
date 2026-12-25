# Chiral flow, quadratic stress, and covariant Pauli potentials

## Intake and source revision

User intake, 2026-12-07:

> stress tensor and anomalies and th space-charge analogy the deformation of the intertial spin frames describing the local flow of intormation form sources to sinks n+ n- sigma+ sigma- chiral fluid space charge chemical potential as geometry generating sclara vector tensor potentials for the covariant firac eqution

Source authority: `nickgou-nuke/info-geometry-lean`, upstream `main` at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, verified through the GitHub connector
and checked out independently. No prior dirty checkout is modified.

## Carrier and conventions

- `R` is a commutative ring, `A` an associative, possibly noncommutative
  `R`-algebra. In particular, take `R = ℝ` for the real-only interpretation.
- The stress identity uses a finite index type and the constant Euclidean
  index contraction. Products are ordered products in `A`.
- The existing `DerivationLieLane R A` supplies an actual Lie action by
  Leibniz derivations. The coefficient connection is a native linear
  one-form `Γ`; its curvature is the constructed CE curvature.
- The adjoint derivative on coefficient fields is
  `∇ad_x a = D_x a + Γ_x a - a Γ_x`. The fundamental derivative on the
  regular module is `∇fund_x a = D_x a + Γ_x a`. They have different roles.
- A local potential is an element `μ : A`, not an external real scalar
  declared central. The formulas retain its covariant derivatives.
- `vecOp` is the existing three-generator split representation with squares
  `(+,+,-)`, in `M₂ (Module.End R A)`. The existing doubled operator is in
  `M₂ (M₂ (Module.End R A))`.

## Existing owners reused

| Owner | Exact input |
|---|---|
| `OperatorAlgebra.DerivationDifferentialForms` | Constructed `connectionCurvature`; `covariantDerivative_leibniz`; `covariantDerivative_commutator` |
| `OperatorAlgebra.DerivationGaugeTransport` | `fundamentalCovariantDerivative`; `fundamentalCovariantDerivative_commutator_eq` |
| `OperatorAlgebra.MaurerCartanFrameTransport` | Certified unit transport, `gaugeForm`, `covariant_frameTransport`, `frameTransport_mul` |
| `Geometry.CliffordConnectionCompatibility` | `covariantDerivative_mulLeft_commutator` |
| `Algebra.NoncommutativeCovariantDiracZornSynthesis` | `vecOp`, `diracZornOp`, the Pauli and doubled square identities |

Related source searches also covered `PureNonCommutativeOperatorSpine`,
`Canonical.ThreeColorOperatorCrossCommutator`, `OperatorAlgebra.InnerDivergenceCharge`,
`OperatorAlgebra.PeirceSpine.TwoSheetRelativeLog`,
`Physics.Thermodynamics.NoncommutativeChiralChemicalPotentialDeformation`,
`Conformal.MaxwellStressConservation`, and the stress readout owners.
This is a bounded source search, not an exhaustive theorem-equivalence audit.

## Explicit maps from a potential to a connection

The general stress and Dirac results take a connection as input. Two optional
models now make potential-to-connection maps explicit:

1. Choose `Γ = exteriorDerivativeZero K μ`. Existing `d₁ d₀ = 0` gives
   `F(x,y) = [D_x μ,D_y μ]`, and the adjoint derivative of the same potential
   is `D_x μ + [D_x μ,μ]`. The generic curvature statement extends existing
   matrix and tensor-colimit specializations in `DerivationMatrixGeometry`
   and `TensorLimitExactConnection`.
2. Choose a scalar covector `t : K.L →ₗ[R] R` and set `Γ_x = t(x) • μ`
   using native `LinearMap.smulRight`. The connection values commute because
   they are scalar multiples of the same operator; no centrality of `μ`
   is assumed. The exact curvature is

   ```
   F(x,y) = t(y) D_x μ - t(x) D_y μ - t([x,y]) μ.
   ```

   With `t(x)=0`, `t(u)=1`, and `t([x,u])=0`, this gives `F(x,u)=D_x μ`.
   This is a precise temporal-potential model with an explicitly supplied
   clock. Its values lie in `R` and are constant under the `R`-linear
   derivations; a clock with varying coefficient functions needs additional
   derivative terms. The bounded owner search also inspected `GrandCanonicalGaugePotentialBridge`
   and `Sp4ContactConnection`; neither supplied this general construction.

These are choices relative to the given derivative action and trivialization.
They do not reconstruct a unique physical connection or a metric from `μ`.
In particular, reconstructing `d(g⁻¹ μ g)` is generally different from gauge
transforming the connection `dμ`. Neither map is identified with the flat
Maurer–Cartan connection `g⁻¹ dg`.

## New implication 1: noncommutative stress balance

For `u : I → A`, define

```
E(u) = Σk u_k u_k
T_ij = u_i u_j + u_j u_i - δ_ij E(u)
ρ = Σi D_i u_i
C_ij = D_i u_j - D_j u_i.
```

For native linear endomorphisms satisfying the explicit Leibniz hypothesis,
derive, without commuting any factors,

```
Σi D_i T_ij = ρ u_j + u_j ρ + Σi (u_i C_ij + C_ij u_i).
```

Specialize `u_i = ∇ad_(e_i) μ` and reuse CE curvature to derive

```
C_ij = ∇ad_[e_i,e_j] μ + F_ij μ - μ F_ij.
```

The source-free, flat, commuting-direction specialization gives vanishing
component divergence. Unit conjugation transports the stress and, with the
constructed Maurer--Cartan connection, its component divergence. A cyclic
scalar functional gives a frame-invariant readout.

Cyclicity kills a bare commutator but leaves the precise weighted identity

```
τ({u, [F, μ]}) = τ([μ, u] F) + τ([μ, u] F).
```

Thus `μ u = u μ` is a sufficient extra hypothesis for that traced force to
vanish. The audit includes real `2 × 2` matrices for which the traced weighted
force is `8`, ruling out the overstrong claim that cyclicity alone removes it.
An explicit companion theorem proves that the potential and weighting
matrices in that example do not commute.

This is doubled Euclidean quadratic gradient stress. In the commutative,
curl-free specialization, dividing by two recovers `div(T/2) = ρ u`.
Interpreting this as electrostatic force additionally requires the physical
identification of `u`, the charge density, and material coefficients.

## New implication 2: actual connection in the Dirac square

Instantiate the existing Pauli identity at `B = Module.End R A`, with
`D_i = ∇fund_(e_i)`. Each commutator becomes

```
[∇fund_x, ∇fund_y] = L_(F(x,y)) + ∇fund_[x,y].
```

The curvature term is the faithful left action, so central curvature is
retained. Reuse Clifford compatibility to derive

```
[L_m, ∇fund_x] = -L_(∇ad_x m).
```

The doubled Dirac square therefore has explicit kinetic, curvature,
frame-bracket, and covariant mass-gradient terms. No commuting-direction or
constant-mass hypothesis is used in the general statement.

## Dependencies and scope limits

The three new owners use the existing CE connection calculus. The stress and
Dirac branches share that calculus; neither branch is claimed to derive the
other. The dependency graph is:

```
Leibniz action + chosen Γ → covariant derivatives and curvature
  → adjoint potential gradient → quadratic stress balance
  → fundamental regular-module action → split Pauli/Dirac square.

Optional choices for Γ: dμ, or t • μ with an explicitly chosen clock t.
```

The following remain outside the declared propositions:

1. A quantum ABJ, gravitational, or conformal anomaly. A nonzero algebraic
   commutator alone does not establish a regularized trace or cohomology class.
2. A stress tensor obtained by varying a Dirac or gravitational action.
3. Full spacetime tensor divergence in a moving frame: the component
   contraction above does not include connection terms acting on tensor indices.
4. A Poisson equation, a constitutive current, a positive state, a chemical
   equation of state, or an emergent metric supplied by operator multiplication.
5. A four-dimensional Lorentz spinor bundle or an analytic common domain for
   unbounded differential operators.
6. Equality between the associative Peirce `N±` and the nonassociative
   operator-valued Zorn `σ±`: the latter can have nonzero squares.

## Verification plan

The repository root build was attempted through the maintained wrapper and
stopped at its absent unrelated `external_refs/Stacks` dependency. The focused
package uses the canonical `../../lean` sources, the identical Lean toolchain,
and the same nine Mathlib dependency revisions selected from the root manifest.
It uses the maintained shared build lock and isolated build outputs. It does
not replace root integration or publication gates.

```
python3 verification/chiral-stress/check.py --cache
python3 verification/chiral-stress/check.py
```

Record compiler, axiom, static, independent mathematical-review, and independent
verification results in `README.md` after they are observed. Source review and
compilation are separate evidence; no completion claim precedes those results.

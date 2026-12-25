# Günaydin–Volin determinant connection: theorem contract

## Source and exact scope

Source: Günaydin and Volin, *The complete unitary dual of non-compact Lie
superalgebra* `su(p,q|m)` via the generalised oscillator formalism, arXiv
1712.01811v1 (2017), §4.2, equations (4.17)–(4.19):
[arXiv HTML, Eq. 4.18 and surrounding discussion](https://arxiv.org/html/1712.01811v1).

Equation (4.18) defines the lowering operator on

\[
\mathcal F_\gamma^{P^2}
 = \mathbb C[x_{11},\ldots,x_{PP},t,t^{-1}]/(\det X-t)
\]

by

\[
a_i(A)=\partial_{x_{iA}}+
 (\partial_{x_{iA}}\det X)(\gamma/t+\partial_t).
\]

The paper identifies this quotient with the coordinate ring of `GL(P)` and
states that the operator gives an oscillator-algebra representation for
arbitrary complex `γ`. The paper then describes the mnemonic
`1 ≃ (Δ†)^γ |0⟩` as heuristic for nonintegral `γ`: the ordinary vacuum is not
in the module and `(Δ†)^γ` is not defined there as a vector.

After substituting `t = det X`, the `∂ₜ` term is part of the total derivative
of a quotient representative `F(X, det X)`. The remaining multiplication term
is `γ (∂det X)/det X`; Jacobi's formula identifies its matrix direction with
`γ tr(X⁻¹ dX)`. This supports viewing the induced differential operator as a
flat rank-one connection on the invertible matrix chart. For arbitrary
nonintegral `γ`, calling the coefficient an ordinary tensor power
`L_det^⊗γ` is not justified without constructing a flat local system or a
cover and its transition data.

## Repository owners inspected

- `lean/InfoGeometry/Analysis/ComplexMatrixLogDetCalculus.lean` owns the
  actual Fréchet derivative of the inverse map and the derivative of the
  complex-matrix log-norm determinant potential. In particular,
  `hasDerivAt_inv_add_smul` proves the ordered matrix inverse derivative along
  an affine path, under an invertibility hypothesis.
- `lean/InfoGeometry/Analysis/ComplexMatrixJacobi.lean` owns the complex
  finite-matrix Jacobi derivative.
- `lean/InfoGeometry/Analysis/FiniteMatrixJacobiDerivative.lean` owns the
  real finite-matrix determinant and logarithmic-derivative readouts.
- `lean/InfoGeometry/LinearAlgebra/ExteriorDeterminantLine.lean` constructs a
  genuine finite-dimensional exterior determinant carrier. It does not
  construct a connection or holonomy.
- `lean/InfoGeometry/Volume/DeterminantBundle.lean` uses a scalar model for a
  real determinant line; it is not the `GL(P,ℂ)` quotient module above.
- `lean/InfoGeometry/Canonical/FiniteDetLineCocycleBridge.lean` proves finite
  determinant identities, a Krein Grassmannian determinant 2-cocycle, and
  chiral/even determinant transformation laws. It does not define this
  logarithmic connection form.
- `lean/InfoGeometry/Volume/FunctorialCocycleCalculus.lean` proves the
  multiplicativity of the determinant character on `GL(n,R)` and the scalar
  log-absolute-determinant chain rule. These are group cocycle results, not the
  differential identity on complex matrices proved below.
- `lean/InfoGeometry/Canonical/SiegelCayleyBerezinianDikinBridge.lean`
  proves Siegel automorphy-factor cocycle identities, which are related
  transformation laws but use a different chart and denominator factor.
- `lean/InfoGeometry/Canonical/SurprisalLoopExactness.lean` proves vanishing
  periods for a real logarithmic determinant-norm differential on closed paths
  under explicit differentiability, nonvanishing, and integrability
  hypotheses. It does not prove complex determinant winding or half-weight
  holonomy.
- `lean/InfoGeometry/SuperGrassmannian/OrthosymplecticSupermatrixBerezinian.lean`
  works with ordinary block matrices and determinant ratios; it does not define
  the required supercommutative line bundle or a coherent-state inner product.
- `lean/InfoGeometry/Superalgebra/DeterminantLineBundleConnection.lean` is the
  imported finite-matrix owner for the limited result below. The current
  working-tree version of `lean/InfoGeometry/All.lean` imports it; that
  pre-existing umbrella edit is outside this task's source changes.

The bounded name/import search found no other consumer or duplicate owner for
the previous placeholder theorem names. The former version of the imported
owner defined `invDeriv` to be the claimed inverse derivative, used ring
distributivity as a “gauge shift,” and stated only scalar sign identities for
the Pfaffian/monodromy labels. Those statements did not establish
differentiation, a gauge cocycle, a path lift, or an Onishi/Pfaffian bundle
identification, so they were removed from the owner.

The displayed `f(X) t^γ` computation also needs a scope correction: for
nonintegral `γ`, this expression is not a vector of the polynomial/Laurent
quotient. For a quotient representative `F(X,t)`, pullback along
`t = det X` produces the total-derivative term from `∂ₜF`; the remaining
`γ d(det X)/det X` is the connection coefficient. The paper itself labels the
fractional-power vacuum interpretation heuristic.

## Lean theorem contract

Carrier: `Mat := Matrix n n ℂ`, with `[Fintype n] [DecidableEq n]` and real
parameterized affine paths. The connection coefficient is

\[
\alpha_\gamma(A;H)=\gamma\,\operatorname{tr}(A^{-1}H).
\]

For `IsUnit A`, the owner proves the actual derivative

\[
D_U\alpha_\gamma(\cdot;V)(A)
=-\gamma\,\operatorname{tr}(A^{-1}UA^{-1}V),
\]

using the imported matrix-inverse derivative. Cyclicity of trace then proves
`D_U αγ(·;V) - D_V αγ(·;U) = 0` for all constant directions `U,V`. The proof
keeps the matrix products ordered and does not define the inverse derivative
as an axiom or as a helper definition. The imported
`ComplexMatrixJacobi.hasDerivAt_det` separately records
`D det(A)[H] = det(A) tr(A⁻¹H)` on the same finite matrix carrier.

The proved result is finite-dimensional and local to the open unit-matrix
chart. The imported Jacobi result uses the same carrier. This file does **not**
yet construct the quotient module
`F_γ^{P²}`, prove its oscillator relations, identify its quotient action with
this connection, or construct a determinant line/local system.

## Remaining closure debt

1. Construct the polynomial/Laurent-polynomial quotient, prove the Eq. (4.18)
   operator descends, and prove its CCR/triple relations on that carrier.
2. Prove the quotient-to-`GL(P)` chart identification and transport the
   operator along it, including the chain rule for the auxiliary `t` variable.
3. If a nonintegral weight is to be called a determinant-line power, construct
   the corresponding local system/cover and its transition/monodromy data.
   The scalar fact `(-1)^2=1` does not prove an Onishi/Pfaffian double cover.
4. Treat the Hermitian Chern/Bergman connection separately. Its metric,
   complex structure, and sign convention must be explicit; it is not the flat
   form `γ tr(X⁻¹dX)`.
5. A Berezinian/super-line extension requires a supercommutative coefficient
   carrier and its own connection and curvature proof.

Disposition: the matrix-form flatness theorem is a finite algebra/analysis
target. The full Eq. (4.18) representation as a determinant-line connection,
its global holonomy interpretation, and the Pfaffian/Chern/super extensions
remain open until those constructions are formalized.

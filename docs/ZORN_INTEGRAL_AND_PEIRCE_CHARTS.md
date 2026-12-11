# Integral Zorn coordinates, the quaternion pair action, and Peirce fractions

Source contract: December 10, 2026. Intake SHA-256:
`e0886051b2618d0b22f8f90469f00740d439d312d6006c4d66ad3fc9f6fedd37`.

Two different multiplication laws are involved. In the Zorn algebra all
products are explicitly bracketed. The fractional chart lives in an
**associative** ring, for example an endomorphism ring acting on a graded
space. Substituting octonion multiplication directly into the chart would
invalidate its graph factorization.

## 1. The order and its pairing

[IntegerSplitOctonionOrder](../lean/InfoGeometry/Algebra/IntegerSplitOctonionOrder.lean)
uses the existing `ZornVectorMatrix ℤ` with coordinates `(a,v,w,b)`.
`coordAddEquiv` and `coordAddEquiv_norm` transport addition and the determinant
to the tuple used by [IntegralZornII44Bridge](../lean/InfoGeometry/Canonical/IntegralZornII44Bridge.lean).
That owner's hyperbolic pairs are `(a,b)` and `(vᵢ,−wᵢ)`, giving
`N = ab − v·w`. The split lattice has four hyperbolic planes. The polar
pairing is **not divided by two**. The scalar extension maps preserve the
explicit product and norm, and are injective in characteristic zero.

[ZornDualLattice](../lean/InfoGeometry/Algebra/ZornDualLattice.lean)
defines `standardLattice` as the additive image in rational coordinates.

* `standardLattice_even` gives `B(X,X) = 2N(X) ∈ 2ℤ`.
  `dual_standardLattice` tests against `E₂₂, E₁₁, Vᵢ, Uᵢ` to read
  `a, b, −vᵢ, −wᵢ`. Thus integrality against this lattice recovers exactly
  its eight integral coordinates. Polarization gives
  `standardLattice_maximal_of_norm` for additive enlargements with integral norm.
* `standardLattice_fg`, `standardLattice_mul` and `standardLattice_maximal`
  give a second, independent maximality statement. A finitely generated
  multiplicatively closed additive enlargement has a fixed positive common
  denominator bound for the first coordinate. Starting at `E₁₁`, iterate
  `W ↦ W (E₁₁ Y)` to realize every power of `Y.a` in that coordinate.
  A reduced denominator > 1 contradicts the bound. Apply this to
  `X`, `X Vᵢ`, `Uᵢ X`, and `U₀ (X V₀)`. This argument assumes neither
  integral norm nor associativity.
* `upper_zero_standard_not_legacy` separates this order from the historical
  [half-coordinate predicate](../lean/InfoGeometry/Algebra/MaximalSplitOrder.lean).
  The test vector `V₀/2` has integral trace and norm but pairs with `U₀`
  to give `−1/2`. The historical predicate excludes this standard lattice
  point. Its public definition is preserved.

For the arithmetic context, compare [Conrad, *Non-split reductive groups
over ℤ*, Appendix B](https://math.stanford.edu/~conrad/papers/redgpZ.pdf).
Maximality here is a statement about containing additive subgroups in the
rational algebra; it is not a classification of all orders or a group-scheme
identification of their automorphisms.

## 2. Orientation and the two quaternion factors

[IntegralZornAndSO4](../lean/InfoGeometry/Algebra/IntegralZornAndSO4.lean)
uses the [existing Hamilton embedding](../lean/InfoGeometry/Algebra/ZornPinorReconstruction.lean) `E(r,x)=(r,−x,x,r)` and
`K=diag(1,−1)`. The real linear equivalence `pairChart` sends
`(a,b) ↦ E(a) + K E(b)`. The inverse uses halves over ℝ, not over ℤ.
The multiplication and norm laws are

```text
(a,b)(c,d) = (a c + d b*, a* d + c b)
N(a,b)     = normSq(a) − normSq(b).
```

For unitary Hamilton quaternions the sandwiches `(p a p*, p b q*)`
preserve multiplication and norm and compose componentwise in the two
parameters. The odd unit forces a kernel element to have `p=q`; the even
imaginary axes force this quaternion to be real, hence a sign
(`unitPairAction_kernel_iff`). The element `(1,−1)` acts as
`(a,v,w,b) ↦ (b,−w,−v,a)`. The theorem `standardLattice_cartan_lift`
identifies the same integral image in the rational and real models.
Reading the raw coordinates as `E(a*) + K E(b*)` interchanges the left and
right parameters of the odd sandwich (`unitPairAction_raw`).

For imaginary `u,v`, the linear coefficient of the polynomial extension of
the action is `D(a,b)=(ua−au,ub−bv)`. The affine parameters `1+tu,1+tv`
are not assumed unitary. On the trace-zero sector, the first quaternion has
three imaginary coordinates and the second has four real coordinates.
`generatorSquareMatrix_trace` computes the sum of the seven diagonal entries
of the matrix of the square:
`tr(D²) = −12 normSq(u) − 4 normSq(v)`. The two unit-axis values give a
ratio of three. This alone does not identify a root subgroup, normalize the
Killing form or construct an isomorphism to a matrix Lie group.

## 3. Associative Peirce charts

[PeirceMoebiusCocycle](../lean/InfoGeometry/OperatorAlgebra/PeirceMoebiusCocycle.lean)
works with an idempotent `P`, complement `Q=1−P` and `X=PZQ`. Write
`G=X+Q`, `J(M,Z)=QMG=CX+D` and `F(M,Z)=PMG U` for a certified inverse
`U` of `J(M,Z)` in the corner with unit `Q`. A unit for the padded
denominator `P+J` supplies such a certificate. The proof uses
`M G = (F(M,Z)+Q) J(M,Z)`. Consequently

```text
J(MN,Z) = J(M,F(N,Z)) J(N,Z).
```

The denominator identity already follows from a supported left inverse.
Two-sided certificates compose in reverse order. For a unit `g`, the
denominator of the reverse chart gives the inverse, and the reverse
fraction recovers `PZQ`. The denominator is a Schur expression at pivot
`−P`. With `U=D⁻¹` in the lower corner and `T=(P+XUC)⁻¹` in the upper
corner, `denominator_woodbury` proves both support equations and both
inverse equations for `U−UCTXU`. No inverse of `X` is required.

[ChartSignCounterexample](../lean/InfoGeometry/OperatorAlgebra/PeirceSpine/ChartSignCounterexample.lean)
specializes the shear and checks a false product order over 2×2 integer
matrices. With `X=I`, `D` the swap, and `C=E₁₁`, the correction using
`(−I−CD⁻¹)⁻¹` in place of `(−I−D⁻¹C)⁻¹` fails even though the proposed
pivot and the actual denominator both have two-sided inverses.

## Scope and reproduction

These are algebraic statements. Quaternionic modular weights, analysis on
symmetric domains, arithmetic group schemes, affine levels, Virasoro central
charges and eta multipliers need separate constructions. No claim about the
build state of a different branch or Lean toolchain is made.

From the root with its pinned toolchain and dependencies:

```sh
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Algebra.IntegerSplitOctonionOrder \
  InfoGeometry.Algebra.MaximalSplitOrder \
  InfoGeometry.Algebra.ZornPinorReconstruction \
  InfoGeometry.Algebra.IntegralZornAndSO4 \
  InfoGeometry.Algebra.ZornDualLattice \
  InfoGeometry.OperatorAlgebra.PeirceMoebiusCocycle \
  InfoGeometry.OperatorAlgebra.PeirceSpine.ChartSignCounterexample
```

The same seven module names can be passed to
[`audit_source`](../tools/quality/reviewed_audit_source.py). Run the emitted
Lean file with `tools/infra/run_locked_lean.py --wait-for-build-lock` and
reconcile the declaration counts using `parse_audit_output`.

# Split Hopf bundle and doubled exchange

This development connects the existing split quaternion projectors and doubled
fibration interface to a concrete map of real quadrics. It uses Mathlib's native
`QuaternionAlgebra`, `unitary`, `Matrix`, `QuadraticForm`, `Homeomorph`,
`Bundle.Trivialization`, `FiberBundle`, and group-action quotient structures.

## The associative split quaternion bundle

The carrier is the previously owned
`QuaternionAlgebra ℝ (-1) 0 1`. Its conjugation and reduced norm satisfy

\[
N(q)=q_0^2+q_1^2-q_2^2-q_3^2,\qquad
q\bar q=\bar q q=N(q)1,\qquad N(pq)=N(p)N(q).
\]

Under `splitQuaternionEquivMatrix`, this reduced norm is the real matrix
determinant. Consequently `unitaryEquivSL2` identifies the native norm-one group
with `Matrix.SpecialLinearGroup (Fin 2) ℝ`. `unitaryHomeomorphSL2` also identifies
their ordinary real topologies. Quaternionic conjugation is not matrix transpose.

The source and base are the actual normalized loci

\[
T=\{(x,y):N(x)+N(y)=1\},\qquad
B=\{(t,z):t^2+N(z)=1\},
\]

and the map is

\[
H(x,y)=\bigl(N(x)-N(y),\;2x\bar y\bigr).
\]

The right action is `(x,y) · u = (x*u,y*u)`. It is registered as a native left
`MulAction` of the opposite gauge group. The theorem
`sameHopf_iff_existsUnique_gauge` proves

\[
H(v)=H(w)\quad\Longleftrightarrow\quad
\exists!u\in\operatorname{unitary}(Q),\;v\cdot u=w.
\]

The gauge is explicitly `star v.1 * w.1 + star v.2 * w.2`. The underlying
`NormalizedColumnGauge` result works over every associative star semiring and a
finite column index. Its proof reconstructs each column from its outer product
and proves both unitary identities. It requires neither positivity nor division.

## Local sections and the full topology

The split norm has a polynomial section at every real value:

\[
r(a)=\left(\frac{a+1}{2},0,\frac{a-1}{2},0\right),\qquad N(r(a))=a.
\]

For `b=(t,z)`, write `a=(1+t)/2` and `c=(1-t)/2`. The two open sets `a ≠ 0`
and `c ≠ 0` cover the entire base because `a+c=1`. On them the sections are

\[
s_N(t,z)=\left(r(a),\frac{\bar z\,r(a)}{2a}\right),\qquad
s_S(t,z)=\left(\frac{z\,r(c)}{2c},r(c)\right).
\]

These are valid also when the relevant component norm is negative. The chart
coordinates are `(H(v), pairing(section(H(v)),v))`; reconstruction is right
multiplication of the section by the gauge coordinate.

`northTrivialization` and `southTrivialization` are actual Mathlib
`Bundle.Trivialization Gauge hopf` values. They give a `FiberBundle Gauge Fiber`
instance on `Fiber b = {v : Total // hopf v = b}`. The dependent total space is
explicitly homeomorphic to the original normalized source, so this construction
retains its real subtype topology.

The map is continuous, open, and surjective. `gaugeOrbitQuotientHomeomorph`
identifies the topological quotient by the actual gauge orbits with the base
quadric. The local charts respect the right gauge action on the model fiber.

## The doubled exchange

Exchanging the two source entries covers a signed conjugation on the base:

\[
J_T(x,y)=(y,x),\qquad J_B(t,z)=(-t,\bar z),\qquad
H\circ J_T=J_B\circ H.
\]

Both maps are involutive homeomorphisms. `SplitQuaternionDoubledHopf.doubledHopf`
instantiates the existing `ModularDoubledRealHopf` interface with this concrete
nonconstant projection. `twistedFiberHomeomorph` carries the fiber over `b` to
the fiber over `J_B b`, and it commutes with the gauge action. The existing
interface's twisted-fiber relation is characterized by a unique gauge of the
exchanged column.

Here “twist” means this proved exchange symmetry. The development does not
identify it with a Tomita modular operator or claim that exchange creates a new
bundle isomorphism class.

## Compatibility with the existing projectors

`SplitQuaternionNativeBridge.nativeEquiv` is an algebra equivalence from the
existing `Coquaternion ℝ` carrier, with basis convention
`(s,x,y,z) ↦ (s,-y,x,z)`. It preserves multiplication, conjugation, the quadratic
norm, and the existing two-by-two matrix representation. Its two-component
restriction identifies the old normalized source and projectors with the new
native source and outer products. Thus equality of the old projector readouts
has the same unique-gauge fiber classification. The bridge also preserves the
existing finite-dimensional projectors and right actions entry by entry.

## Compact/split quadratic identity and octonion boundary

`HopfQuadraticMap` proves the parameterized four-coordinate identity over any
commutative ring. The parameter `-1` gives the complex sign convention; `1`
gives the split-complex convention. This module constructs the corresponding
map on normalized quadratic loci without claiming a bundle from the identity
alone.

`SplitOctonionHopfNullCone` uses the full real Zorn multiplication, including
its cross-product terms. It constructs the quadratic Hermitian map

\[
(x,y)\longmapsto
\begin{pmatrix}N(x)&x\bar y\\y\bar x&N(y)\end{pmatrix}
\]

and proves its determinant is zero. The displayed matrix is an injective
encoding of the Hermitian coordinates, not a multiplicative matrix
representation of the nonassociative algebra. The off-diagonal entry is
bilinear in `x` and `y`, whereas the whole map is quadratic in their pair.
The determinant
`α*β - N(z)` is a native real `QuadraticForm`; `determinantIsometry` is an
explicit linear isometry to five positive and five negative squares. Trace
normalization gives the split Hopf target equation and excludes the zero
Hermitian vector. Component exchange is compatible with conjugating the
off-diagonal entry.

The octonion development proves these multiplication-sensitive quadratic and
exchange statements. It does not impose an associative unit-octonion group,
construct an octonionic principal bundle, or construct a Spin/Pin
representation. Those statements have different mathematical requirements.

## Owner map

`InfoGeometry.All` imports the four primary entry points and thereby exposes
all the owners below. Each entry point can also be imported separately.

| Module under `InfoGeometry` | Content |
|---|---|
| `Canonical.SplitQuaternionNorm` | Reduced norm, matrix determinant, native unitary–SL₂ group equivalence, polynomial norm section |
| `Canonical.SplitQuaternionTopology` | Ordinary real topology and the SL₂ homeomorphism |
| `Projective.NormalizedColumnGauge` | General noncommutative normalized-column and unique-gauge theorem |
| `Projective.SplitQuaternionHopfAlgebra` | Hopf map, exact fibers, rational section identities, exchange |
| `Projective.SplitQuaternionHopfBundle` | Native charts, bundle, continuous action, topological orbit quotient |
| `Projective.SplitQuaternionNativeBridge` | Existing coquaternion projector and action compatibility |
| `Categorical.SplitQuaternionDoubledHopf` | Concrete doubled interface and twisted fiber homeomorphism |
| `Projective.HopfQuadraticMap` | Parameterized compact/split polynomial identity |
| `Canonical.SplitOctonionHopfNullCone` | Real Zorn Hopf quadratic map and signature-(5,5) determinant isometry |

The supported target is a real topological split quaternion bundle. No smooth
manifold structure, global homotopy classification, physical charge, or GRH
consequence is asserted by these modules.

An identification with an Arnold `Diff/SDiff` measure-orbit quotient would
require an additional map and compatibility theorem. That identification is
not part of this development.

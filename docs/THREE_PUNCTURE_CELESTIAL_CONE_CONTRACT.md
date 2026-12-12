# Three punctures, real Pauli operators, and radial causal order

## Intake and authority

User request, 3 December 2026: epistemically compile and implement the supplied
discussion, with punctures `(0,1,infinity)` and a four-dimensional causal-cone
interpretation of spherical propagation with radial time.

The unmodified attachment is preserved as
[`intake/20261203-punctured-celestial-cone.txt`](intake/20261203-punctured-celestial-cone.txt).
Its SHA256 is
`b168d9b99d065093712051eb96dd9e99e79cb5ba587a6f271ef56d7a76db3cf8`.
Implementation base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
Toolchain: Lean 4.34.1; Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`.

This is a finite real operator, chart, and causal-order task. The source
discussion also contains holographic, supergravity, anomaly, and monodromy
proposals. Those proposals are not assumptions or conclusions of this task.

## Exact existing owners

- `Canonical.RealPauliPfaffianKernel` owns the real Pauli matrices, the signed
  `intervalSq`, `phasePauli_pfaffian`, `pauli_det`, `pauli_mul_cosolder`, and
  `pauli_sub_det_eq_zero_iff`. The signed interval comes from an actual skew
  real matrix and its oriented Pfaffian. The ordinary real determinant is the
  square of that interval and does not determine its sign.
- `Clifford.GullDoranPseudoscalarBridge` owns the real phase and Pauli
  generators, including the block-exchange matrix `realSigma1`.
- `Twistor.Cl55MinkowskiCelestialSlice` owns `Minkowski13`, `minkowskiSlice`,
  `Q55_minkowskiSlice`, the normalized `CelestialSphere`, and the injective
  native projective map `celestialNullPoint`.
- `Twistor.Cl55MinkowskiCelestialSliceTopology` separately owns the existing
  compactness and embedding results. This task does not reprove them or infer
  a new quotient topology from polynomial calculations.
- `Geometry.AnharmonicPunctures` owns the complex-coordinate puncture
  permutations and their Coxeter relations. The new operators realize the
  corresponding explicit real coordinate transformations on the Pauli cone.
- `Projective.ThreePointLogarithmicForms` owns actual logarithmic covectors,
  alternating two-forms, the Arnold relation, and the homogeneous
  `(0,z,1,infinity)` cross-ratio normalization.
- `Projective.PuncturedAffineLogDeRhamBridge` concerns the Laurent,
  twice-punctured case; it is not a three-puncture de Rham computation.

The repository search also inspected its other causal, radial, and twistor
owners. The `(1,1)` and split `(2,2)` causal relations have different carriers.
No concrete future-causal partial order on the selected native real
four-coordinate carrier was found in that search. The existing
`Conformal.MannheimWeylKazanasCosmology.radialLaplacian` is a static radial
differential operator; it does not supply a time-dependent spherical-wave
theorem.

## Carrier and signature

The coordinate carrier is the native real vector space `Fin 4 -> Real`.
The operator carrier is native `Matrix (Fin 4) (Fin 4) Real`.
The existing signed interval is

```
intervalSq t x y z = t^2 - x^2 - y^2 - z^2.
```

Every new matrix action is on this stated finite-dimensional carrier. Its
relation to the existing Pauli representative is proved by actual matrix
congruence, retaining multiplication order.

For norm statements, the spatial carrier is
`EuclideanSpace Real (Fin 3)`. The default norm on a bare function space
`Fin 3 -> Real` is not used as the Euclidean norm.

## Acceptance targets and actual dependency order

### A. Real chart and noncommuting operators

Define the homogeneous null representative

```
C(u,v) = (1+u^2+v^2, 2u, 2v, u^2+v^2-1).
```

Prove positive time and zero signed interval, then reuse the existing
Pfaffian and determinant theorems to obtain singularity of the actual Pauli
operator.

The two real Lorentz operators are

```
A = diag(1,1,-1,-1),
B = [[3/2,-1,0,-1/2], [1,-1,0,-1],
     [0,0,-1,0], [1/2,-1,0,1/2]].
```

Prove their coordinate formulas, interval preservation, involutions,
`(A*B)^3=1`, and `A*B != B*A`. Reuse `realSigma1` for the inversion spinor
lift and construct the exchange lift. Prove the corresponding Pauli
congruences and the spinor central relation with cube `-1`.

Prove the chart covariance formulas

```
B C(u,v) = C(1-u,-v),
A C(u,v) = (u^2+v^2) * C(u/(u^2+v^2), -v/(u^2+v^2))
```

with a nonzero denominator in the second statement. The marked homogeneous
rays are `C(0,0)`, `C(1,0)`, and `(1,0,0,1)`. These statements concern
puncture automorphisms; no loop-monodromy or bundled symmetric-group action
is inferred from the Coxeter relations alone.

### B. Deleted sphere and explicit inverse

Normalize the positive time coordinate to obtain

```
n(u,v) = (2u, 2v, u^2+v^2-1)/(1+u^2+v^2).
```

Connect this to the existing `CelestialSphere` and its projective-null map.
The three marked directions are south `(0,0,-1)`, east `(1,0,0)`, and north
`(0,0,1)`. Construct an explicit equivalence between the real plane with
`(0,0)` and `(1,0)` removed and the sphere with these three points removed.
The affine chart already omits infinity. Its inverse is

```
(u,v) = (n_x/(1-n_z), n_y/(1-n_z)).
```

For a future-null four-vector away from the infinity ray, the homogeneous
inverse is

```
lambda = (t-z)/2, u=x/(t-z), v=y/(t-z), X=lambda*C(u,v).
```

Prove the denominator conditions and reconstruction rather than assuming
them. A metric-sphere statement must use the Euclidean carrier explicitly.

### C. Causal order and radial propagation

Define the closed future cone by nonnegative time and nonnegative signed
interval. Show this is equivalent to `norm spatial <= time`. This norm
criterion supplies reflexivity, transitivity, and antisymmetry of causal
separation and an explicit native `PartialOrder` value; it does not replace
the existing pointwise order instance globally.

Prove preservation under the two puncture Lorentz operators. For unit
Euclidean direction `n`, use

```
futureRay(r,n) = (r,r*n),
pastRay(r,n) = (-r,r*n).
```

Prove the null equations, spatial radius, and null separation along fixed
directions. Future-causal comparison along the future ray is exactly `r<=s`;
along the past ray it is `s<=r`. The sheet exchange is time reflection
`(t,x) -> (-t,x)`, retaining the same angular punctures. Global negation also
applies the antipodal map and is a different convention.

## Scope barriers

- A four-dimensional spacetime has three-dimensional nonzero cone sheets and
  two-dimensional spherical sections. These are not four-dimensional spheres.
- Two independent Riemann spheres form a real four-dimensional product. A
  Lorentzian reality restriction is needed to relate the Segre factors to a
  single real celestial sphere. No unrestricted identification is claimed.
- The attachment's `RealDualTwistor` doubling of a real four-dimensional
  carrier is eight-dimensional, with neutral signature `(4,4)`; it is not the
  four-dimensional Lorentz carrier.
- Radius is a time parameter on the specified null rays. No global
  identification of radius with time or modular time is asserted.
- Time reflection retains the physical angular coordinate `x/abs(t)`. In
  projectivization by all nonzero real scales, `(-r,r*n)` instead normalizes
  to `(1,-n)`. No claim that time reflection fixes the positive-time
  projective celestial point is made.
- The native metric-sphere bridge is an explicit subtype equivalence, not a
  bundled homeomorphism or isometry. Positive radial injectivity and unique
  homogeneous reconstruction are separate results; no global bundled
  punctured-cone equivalence is inferred from them.
- Null wavefront propagation does not prove a field equation, global
  regularity at the apex, a distributional source, or a spherical-wave PDE.
- Three-puncture loop monodromy, its ordered product relation, and the
  two-generator logarithmic cohomology require their own constructions.
- No BPS equation, anomaly coefficient, supergravity solution, or holographic
  reconstruction theorem is promoted by this implementation.

## Verification

Candidate generation, independent mathematical audit, and independent native
QA are separate roles. The intended validation is the exact selected source
closure under the repository build lock, with source hashes, pinned compiler
and dependencies, warnings as errors for the new owners, maintained source
and semantic checks, and a transitive declaration-axiom audit.

Independent semantic review and fresh native QA-A both passed for proof
commit `debc9d7bf34b3f1ce2a0b774d4f8b7653caf7af2`. The complete selected
closure of 18 local modules compiled. The new owners had zero warnings under
warnings-as-errors. The native audit accepted all 193 owned declarations,
including generated declarations, with no unsafe/partial declarations or
local axioms and only `propext`, `Classical.choice`, and `Quot.sound` as
transitive axioms. Source and tool hashes were independently reconciled
against the frozen commit before and after the run.

See the [acceptance record and raw native evidence](verification/three-puncture-celestial-20261203/README.md)
for the exact command, compiler and dependency pins, declaration counts,
source hashes, independent review, and remaining publication requirements.
The selected check does not certify the full repository or replace a
publication gate. No push or pull request was created; normal publication
requires the separately provisioned root and external compatibility
environments described in that record.

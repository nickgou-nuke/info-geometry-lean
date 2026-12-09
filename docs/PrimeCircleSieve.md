# Prime Circle Sieve: arithmetic, geometry, and kernel projection

## Theorem contract

**Status: draft proof candidates.** The sections below specify the intended exact
statements and implemented proof bodies. Acceptance is limited to the compiler
results recorded in the validation section; the complete patch is not yet
kernel-verified.

The [preserved intake](PrimeCircleSieveIntake.md) proposes an exact identification
between proper-multiple circle chains and the kernel of a positive collision
operator. This implementation uses native natural-number divisibility, genuine
Euclidean circles, real matrices, and real square-summable sequences. Each
change of carrier has an explicit compatibility theorem.

The finite carrier is `Matrix (Fin N) (Fin N) ℝ`, with integer label `i.val + 2`.
Thus `N` is the number of coordinates, and the window is $2,\ldots,N+1$.
The infinite carrier is `lp (fun _ : ℕ => ℝ) 2`, with the same label convention.
The implementation does not implicitly extend its results to complex scalars.

Define the finite set and collision count

\[
D(n)=\{d\in\mathbb N:2\le d<n,\ d\mid n\},\qquad c(n)=|D(n)|.
\]

For $n\ge2$, the arithmetic target is

\[
c(n)+2=\tau(n),\qquad c(n)=0\iff \operatorname{Prime}(n).
\]

The infinite diagonal multiplier has its actual domain:

\[
\mathcal D(K)=\left\{x\in\ell^2(\mathbb N;\mathbb R):
  \sum_i\big(c(i+2)x_i\big)^2<\infty\right\},\qquad
(Kx)_i=c(i+2)x_i.
\]

It is a native `LinearPMap`, not a continuous linear map. The prime projection
is a native bounded `ContinuousLinearMap`:

\[
(Px)_i=\mathbf1_{\operatorname{Prime}(i+2)}x_i.
\]

The principal target is

\[
P^2=P=P^*,\quad \|Px\|\le\|x\|,\quad
\operatorname{range}P=\ker K
=\overline{\operatorname{span}_{\mathbb R}
  \{e_i:\operatorname{Prime}(i+2)\}}.
\]

The count operator is positive and symmetric on its dense domain. The explicit
weights $c(2^{m+2})=m+1$ imply that it has no bounded extension to all of the
Hilbert space. No spectral theorem for unbounded self-adjoint operators is
needed to identify this kernel projection, and such a theorem is not claimed.

## Dependency order

Edges below represent actual imports and implemented carrier-bridge proof candidates.

```mermaid
flowchart TD
  A["Native divisors and primality"] --> B["Circle and sine incidence"]
  A --> C["Finite collision matrices"]
  A --> D["Hilbert multiplier and projection"]
  C --> E["Canonical inverse identities"]
  C --> F["Finite-to-Hilbert compatibility"]
  D --> F
```

The native arithmetic fact is shared by the geometric and operator readings.
No assertion that one picture physically causes the other is introduced.

## Owner map

All six owners are exported by `InfoGeometry.All`.

| Owner | Actual content and principal declarations |
|---|---|
| [PrimeCircleSieve.lean](../lean/InfoGeometry/Arithmetic/PrimeCircleSieve.lean) | `collisionDivisors`, `collisionCount`; membership, finite indicator sums, `collisionCount_add_two`, `collisionCount_eq_zero_iff_prime`, square-root sieve, and prime-power weights |
| [PrimeCircleSieveGeometry.lean](../lean/InfoGeometry/Arithmetic/PrimeCircleSieveGeometry.lean) | `Metric.sphere` in `ℂ`; circle equation, diameter endpoints, adjacent-circle intersection, `chainHits_iff_dvd`, `sine_eq_zero_iff_dvd`, antiperiod/period, and geometric chain counts |
| [PrimeCircleSieveKernel.lean](../lean/InfoGeometry/Arithmetic/PrimeCircleSieveKernel.lean) | Actual finite chain matrices, their sum, positivity, `range_primeProjector_eq_ker_collisionMatrix`, explicit reciprocal matrix, and `primeProjector_eq_one_sub_collision_product` |
| [PrimeCircleSieveInverse.lean](../lean/InfoGeometry/Arithmetic/PrimeCircleSieveInverse.lean) | The constructed reciprocal satisfies existing canonical Moore–Penrose and Drazin predicates; both canonical range projectors select the composite coordinates |
| [PrimeCircleSieveHilbert.lean](../lean/InfoGeometry/Arithmetic/PrimeCircleSieveHilbert.lean) | Native bounded coordinate projections, explicit `collisionDomain` and `collisionOperator`, positivity/symmetry, kernel/range equality, closed prime span, density, and no bounded extension |
| [PrimeCircleSieveCompatibility.lean](../lean/InfoGeometry/Arithmetic/PrimeCircleSieveCompatibility.lean) | Injective finite-window embedding into actual `lp`; compatibility of chain, prime, and collision operators; an actual `HasSum` of the chain series on each coordinate vector |

### Arithmetic and geometric distinctions

`collisionDivisors n` is `n.properDivisors.erase 1`. It excludes both trivial
chains $1$ and $n$, while the full geometric chain count equals
`n.divisors.card`. The primality characterization and subtraction of two retain
the hypothesis $2\le n$. They do not classify zero or one as primes.

The square-root sieve uses `Nat.sqrt` and Mathlib's native
`Nat.prime_def_le_sqrt`. It proves exactly the same primality predicate as the
full proper-divisor test; it is not an asymptotic efficiency theorem.

The circles are genuine metric spheres in the complex Euclidean plane. Using
the complex norm avoids accidentally describing squares with the default
product norm on `ℝ × ℝ`. Their centers lie on the real axis, which intersects
each circle at the two ends of a diameter. Positive-diameter neighboring
circles have exactly one common point.

The equality of chain incidence and divisibility counts each distinct step
once. Counting individual circles instead would count both adjacent circles
at each positive multiple. The associated sine wave has a zero set spaced by
$d$, antiperiod $d$, and period $2d$. Its divisibility theorem assumes $d>0$.

### Finite operators and existing inverse conventions

For coordinate $i$ with integer label $i+2$,

\[
Q_{d,N}=\operatorname{diag}\bigl(\mathbf1_{d\in D(i+2)}\bigr),\qquad
K_N=\sum_{d<N+2}Q_{d,N}
=\operatorname{diag}\bigl(c(i+2)\bigr).
\]

Each $Q_{d,N}$ is an idempotent Hermitian positive-semidefinite matrix, and the
chain projectors commute. The prime matrix $P_N$ is Hermitian and idempotent,
and its native linear-map range equals the native kernel of $K_N$.

The explicit reciprocal is

\[
K_N^+=\operatorname{diag}\bigl(c(i+2)^{-1}\bigr),
\qquad 0^{-1}=0,
\]

and satisfies the four existing canonical Penrose laws. It also satisfies the
existing Drazin laws at index one; no minimal-index assertion is made.

\[
K_NK_N^+=K_N^+K_N=I-P_N,\qquad P_N=I-K_NK_N^+.
\]

The canonical Drazin owner's `projection` is $AA_D$, a range projector. It
therefore equals the composite projector here. Its complement is the prime
kernel projector. These conventions are checked in the source rather than
inferred from a name.

The composite projector has coefficients zero or one. Collision multiplicities
belong to $K_N$, not to the complementary projector.

### Infinite-dimensional scope and compatibility

`coordinateProjection` reuses Mathlib's `lp.mapCLM` for a uniformly bounded
family of coordinate maps. An `IsStarProjection` proof candidate supplies
the idempotence and self-adjointness obligations for orthogonal projection.

The multiplier domain is a submodule defined by `Memℓp`. Proof candidates
identify membership with summability of the weighted squares and place finite
coordinate vectors in the domain. The closed-span and domain-density proof
candidates use Mathlib's `lp.hasSum_single` expansion.

The finite embedding is constructed as

\[
\iota_N(x)=\sum_{i:\mathrm{Fin}\,N}x_i e_i.
\]

The code supplies proof candidates for injectivity, coordinate preservation,
vanishing outside the finite window, membership of every image in
$\mathcal D(K)$, and the following identities:

\[
P\iota_N=\iota_NP_N,\qquad
Q_d\iota_N=\iota_NQ_{d,N},\qquad
K\iota_N=\iota_NK_N.
\]

For each coordinate vector $ae_i$, a native `HasSum` proof candidate states
that the finitely supported chain series has sum $K(ae_i)$ in the Hilbert
topology. Its scope is coordinate vectors. Convergence of partial chain sums
on every vector in the maximal domain and convergence in operator norm
remain outside this result.

## Existing owners reviewed

The search used exact terms, alternate arithmetic/operator formulations, and
the actual declarations of the following relevant owners. Searches across
`lean/`, `proofs/`, and `lib/InfoGeometryCore` are lexical evidence, not a global
semantic proof that no equivalent formulation exists anywhere in the repository.

| Existing source | Relationship and boundary |
|---|---|
| Mathlib `NumberTheory/Divisors.lean` | Native proper divisors, divisor cards, prime-power divisor lists, and primality criteria are reused directly. |
| Mathlib `LinearAlgebra/Matrix/Diagonal.lean` | Native diagonal range/kernel formulas and matrix action are reused. |
| Mathlib `Analysis/Normed/Lp/lpHolder.lean` and `Analysis/InnerProductSpace/l2Space.lean` | Actual bounded coordinate maps, inner products, and convergent coordinate expansions are reused. |
| `Canonical/MoorePenrose.lean` and `Canonical/Drazin.lean` | Existing inverse predicates and projector conventions are instantiated for the constructed matrix. |
| `Arithmetic/PrimeFactorCount.lean` | Counts prime factors with multiplicity ($\Omega$), a different statistic from the divisor count ($\tau$). |
| `Arithmetic/PrimeBitFiniteKernelIndexBridge.lean` | Boolean-register parity and a two-term complex; a different carrier from the divisor sieve. |
| `Canonical/FiniteOperatorBooleanAlgebra.lean` | Pointwise split-Clifford sectors on a supplied prime register; not the proper-divisor collision multiplier. |
| `Arithmetic/PhysicsRiemannHypothesisFinite.lean` | Concrete finite prime lists and counts; does not provide the general collision kernel theorem. |
| `proofs/TwelveFoldArithmetic.lean` | Concrete proper-divisor computations at four and twelve, not the general chain/operator construction. |
| `Projective/GrassmannPluckerMeetAndCircleSpace.lean` | Homogeneous projective circle/tangency carrier. No unsupported identification with the new metric carrier is inserted. |
| `Arithmetic/NumberFieldDedekindZetaEulerProduct.lean` | Euler product and convergence statements with explicit multiplicativity/factorization and summability assumptions. |
| `Arithmetic/PrimeCutoffFiniteEuler.lean` and `Arithmetic/PrimeValuationMellinFourierBridge.lean` | Finite Euler identities and prime-bit Mellin readouts; neither supplies a sine-to-zeta spectral correspondence. |

## Analytic boundary

The circle-sieve construction establishes an exact arithmetic kernel. It does
not identify the spectrum of an independent differential or dynamical operator
with the nontrivial zeros of the Riemann zeta function.

The primary native precedent for the Euler product is Mathlib's
`riemannZeta_eulerProduct_hasProd` / `riemannZeta_eulerProduct_tprod` in
[Mathlib’s Euler-product source](https://github.com/leanprover-community/mathlib4/blob/d13f23b723b8a846827a245b89c10fc7d3f11612/Mathlib/NumberTheory/EulerProduct/DirichletLSeries.lean), under $1<\Re(s)$. Their
factorization and convergence premises do not follow from the circle-incidence
theorem. The Riemann explicit formula, a Hilbert–Pólya correspondence, and any
claim about the Riemann hypothesis remain separate targets.

## Validation and publication status

**Draft publication: complete native verification is pending.** The user requested
publication after being told that the checks were interrupted and the root
publication gate remained unresolved. This draft preserves the reviewed
implementation and prepared repairs; it is not a kernel-verified release.

| Surface | Observed verification status |
|---|---|
| Static source gates | Strict staged proof-integrity gate and strict OpenGauss screening passed. The semantic audit found zero findings across the seven changed Lean files. The whitespace check passed. These checks do not establish native Lean verification. |
| Arithmetic owner | Compiled with exit zero and zero warnings. Its source is unchanged from the successful scoped run. |
| Geometry owner | The earlier snapshot compiled with exit zero and six lint warnings from three redundant `ring` calls. Those calls have been removed; the final source has not been rechecked. |
| Finite matrix owner | The earlier run stopped at the unavailable `Mathlib.Tactic.Omega` import. The import, Matrix notation scope, and diagonal-subtraction rewrite have been corrected; the final source has not been rechecked. |
| Hilbert owner | The earlier run reported elaboration errors. Repairs address predicate decidability, explicit pointwise domain operations, partial-map coercions, and the closed-range argument. The final source has not been rechecked. |
| Inverse and compatibility owners | No accepted native check of the final source is available. |
| Native declaration axiom audit | No completed acceptance audit for this patch. |
| `InfoGeometry.All` and root publication gate | Not run. The current root configuration lacks the Coxeter and OAI source trees. |

The native checks used the maintained `tools/quality/check_clifford_dirac.py`
implementation with the user's previously approved task-private locks and
separate outputs. Dependency caches were used for imports; output was confined
to the task directories. The two selected-root groups were:

```text
InfoGeometry.Arithmetic.PrimeCircleSieve
InfoGeometry.Arithmetic.PrimeCircleSieveGeometry
InfoGeometry.Arithmetic.PrimeCircleSieveKernel
InfoGeometry.Arithmetic.PrimeCircleSieveInverse
```

and:

```text
InfoGeometry.Arithmetic.PrimeCircleSieveHilbert
InfoGeometry.Arithmetic.PrimeCircleSieveCompatibility
```

The runs were interrupted or failed before overall acceptance. Earlier compiler
success for one owner must not be read as approval of the remaining owners or
of the final repaired sources.

A fresh static header traversal from the current `InfoGeometry.All` found
22,107 locally available modules, with eight Coxeter and 23 OAI module boundaries.
The configured Coxeter gitlink remains
`857527a5ee35ddb64127654b821aabd99d2c178d`; the configured OAI directory is absent
and has no source revision recorded in the inspected root configuration. These
are observed local prerequisites, not a new claim about current remote
availability. Toolchain, dependency pins, and repository gates are unchanged.

The workflow `.github/workflows/prime-circle-sieve.yml` checks the six selected
owners with the repository's existing source-closure checker and full native
declaration axiom audit. It fixes the existing Lean/Mathlib pins, uses fresh
repository outputs, and requires zero warnings in the selected owners. It is
a scoped check and does not claim that `InfoGeometry.All` or the whole root
package compiled.

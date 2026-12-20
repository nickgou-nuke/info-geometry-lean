# Noncommutative convexity in C*-bimodules

## Archive status

This document restores the formalization contract recorded in the conversation.
It is a reconstructed report, not a byte-for-byte recovery of the lost working
file. The mathematical modules are included as source candidates. Their native
verification did not finish in the observed session; no new kernel acceptance
is claimed. See the archive's recovery and verification record.

## Source

M. Kian and M. Dehghani, *A noncommutative convexity in C*-bimodules*,
Surveys in Mathematics and its Applications **12** (2017), 7–21.

- Publisher: <https://utgjiu.ro/math/sma/v12/a12_02.html>.
- Original attachment: `p12_02.pdf`, 15 PDF pages.
- Recorded attachment SHA256:
  `c2f2055e017984f37fe8471a1dabe8a5c65dc5ab1481a477f652c91bb5ed8903`.
- Original checkout: `4e881dff830f1da0474b39912a6777f3e1122063`.
- Observed upstream base: `73513a3e99bd421f234506da4eb17d75121ac39b`.
- Lean: 4.34.1. Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.

## Exact operation

For a left A-action and a right B-action on E, define closure under

\[
z=\sum_i a_i x_i b_i,
\qquad \sum_i a_i a_i^*=1_A,
\qquad \sum_i b_i^*b_i=1_B.
\]

The two coefficient families are independent. In Lean the term is
`a i • (MulOpposite.op (b i) • x i)`, using native `Module A E` and
`Module Bᵐᵒᵖ E`. The closure predicate itself makes sense without assuming
that the two actions commute; a genuine bimodule supplies `SMulCommClass`.
The norm theorem that reverses the written action order explicitly requires
that class.

The definition permits `Fin 0`. Therefore unconditional empty-set closure is
not asserted when both coefficient rings may be trivial. The nonempty-to-zero
result instead uses two disjoint coefficient supports and is valid in every
characteristic.

Native `CStarModule A A` has `inner A x y = y * star x`. A conventional right
Hilbert B-module is consequently represented over `Bᵐᵒᵖ`, as in the repository's
existing `KSGNSModule`.

## Proof order and owners

| Module | Public theorem statements | Role |
| --- | ---: | --- |
| `BimoduleConvexity` | 16 | Two closure predicates; zero membership, unitary invariance, singleton classification, ordinary convexity, topological closure, and C*-convex specialization. |
| `CStarBimoduleConvexityNorm` | 5 | Native noncommutative row–column Cauchy–Schwarz and subunital regular-algebra norm bounds. One additional private theorem helper is included. |
| `CStarBimoduleNorm` | 6 | Positive defect, order estimate, native right-module norm bound, reversed action order, and the actual closed-ball predicate. |
| `CStarBimoduleNormRepresentation` | 1 | Adapter for a unital continuous left representation with the KSGNS adjointness interface. |
| `PeirceBimoduleConvexity` | 4 | Existing Peirce-corner closure and its norm bound, using local corner units. |

These are source counts: 32 public theorem statements, two predicates, and one
private theorem helper. `BimoduleConvexityAudit` is a separate native audit
program covering the five mathematical owners, including generated/private
kernel constants. Its successful execution remains unobserved.

### Regular C*-algebra proof

For contractions x_i in an arbitrary unital C*-algebra,

\[
\left\|\sum_i a_i x_i b_i\right\|
\leq \left\|\sum_i a_i a_i^*\right\|^{1/2}
       \left\|\sum_i b_i^*b_i\right\|^{1/2}.
\]

The proof uses native `WithCStarModule A (ι → A)` with its induced module
norm, rather than the ordinary function supremum norm. The inner product of
the vectors `(star (x i * b i))` and `a` is the desired operator sum.
Native Cauchy–Schwarz and
`star (b i) * star (x i) * x i * b i ≤ star (b i) * b i` give the bound.

Thus `∑ a_i a_i* ≤ 1` and `∑ b_i* b_i ≤ 1` preserve every fixed radius-r
ball for `r ≥ 0`. These inequalities are weaker hypotheses than equality
normalization. The radius-zero branch is handled before taking a scalar inverse.

### Abstract right-module proof

Assume a native right C*-module and a unital left action satisfying

\[
\langle ax,y\rangle_B=\langle x,a^*y\rangle_B.
\]

Put `y_i=x_i b_i` and `z=∑ a_i y_i`. The exact defect identity is

\[
\sum_i\langle y_i-a_i^*z,\ y_i-a_i^*z\rangle_B
=\sum_i\langle y_i,y_i\rangle_B-\langle z,z\rangle_B.
\]

Positivity and `‖x_i‖ ≤ M`, with `M ≥ 0`, imply

\[
\langle z,z\rangle_B
\leq \sum_i b_i^*\langle x_i,x_i\rangle_B b_i
\leq M^2\sum_i b_i^*b_i=M^2 1_B,
\qquad \|z\|\leq M.
\]

The left coefficient algebra need only be a star ring for this normalized-row
argument. No trace, fullness, second compatible inner product, or matrix
amplification is assumed. The right action needs only the `SMul` data used by
native `CStarModule`; the set-closure corollary has a full right `Module`.

For the row map `R(y)=∑ a_i y_i`, its formal adjoint is `R* z=(a_i* z)_i`.
The normalization gives `R R*=1`, so `R*R` is a projection. The defect is the
algebra-valued self-pairing of `(1-R*R)y`. The source proves the finite-sum
identity directly, without introducing a separately bundled row operator.

## Direct repository connections

### Peirce corners

Let P be a star projection and Q=1-P. The existing sets `peirce11 P`,
`peirce10 P`, and `peirce00 P` represent PCP, PCQ, and QCQ. Reusing the existing
corner multiplication theorems proves that the two-sided sum stays in PCQ.
The correct normalization is

\[
\sum_i a_i a_i^*=P,\qquad \sum_i b_i^*b_i=Q.
\]

Both P and Q are bounded above by the ambient unit, so the regular-algebra
subunital estimate gives the radius bound. Requiring the ambient identity in
both nontrivial corners would make the intended application degenerate.

For x,y in PCQ the existing `peirce10_mul_peirce10_eq_zero` gives xy=0. Thus a
trace pairing τ(xy) vanishes there, while the positive product `star x * y` lies
in QCQ and satisfies `‖x‖² = ‖star x * x‖`. The same corner can therefore be isotropic for
the neutral trace form and carry a nontrivial positive norm.

Algebraic closure needs only idempotency; the normed theorem explicitly needs
a star projection. It does not construct C*-algebra instances on corner subtypes.

### KSGNS and correspondences

`CStarModuleKSGNS` already supplies `KSGNSModule`, `ksgnsLeftRep`, and
`ksgnsLeftRep_adjoint`. The new representation adapter consumes exactly that
unital representation and adjointness interface, inducing `Module A E` locally
with `Module.compHom`. It assumes no representation norm bound. It does not
import or separately reverify the KSGNS construction.

The repository's scalar-Hilbert `HilbertCorrespondence` is a related carrier;
it must not be identified with the paper's pair of algebra-valued inner products.

### Kraus and information geometry

The adjoint-paired specialization `∑ c_i* x_i c_i` is the existing Kraus-type
operation. Independent left/right coefficient families need not preserve
positivity. Even the unital Kraus specialization needs the appropriate second
normalization before trace preservation can be asserted.

Every nonempty bimodule-convex set contains zero: repeat an input x and choose
`a=(0,1)` and `b=(1,0)`. Consequently a trace-one state space is not directly
closed under the unrestricted operation. Operator amplitudes, module vectors,
and Peirce corners are the natural carriers.

The prior Aitchison action `Ad(rP+Q)` preserves different forms. It multiplies
PCQ by r and can expand the operator-norm unit ball when r>1. This paper does
not imply contractivity of that action or construct Tomita–Takesaki flow.

## Corrections and remaining work

The [paper audit](bimodule-convexity-2017/paper-audit.md) reviews all 17 numbered
items. The [coverage table](bimodule-convexity-2017/paper-coverage.md) distinguishes
present source statements from consequences and remaining constructions.

The central correction replaces the false sum/supremum estimate in Theorem 9
and the misindexed matrix inner products in Theorem 10. The final estimate in
Theorem 10 also needs its radius factor and square roots restored.

This development does not claim all 17 items, a new bundled two-inner-product
imprimitivity object, equality with a separately supplied left norm, concrete
infinite-column or rectangular instances, finite segment constructions,
certified regrouping, or unrestricted internal polar decomposition.

## Observed validation

The original source passed independent mathematical review and the scoped
strict staged source gate. The first native build reported a closure-name
collision and linter warnings in the foundational file. The recorded repair
qualified `_root_.closure`, removed the unused commutation section instance,
removed an unused simp argument, and replaced deprecated conditional lemmas.
The build was still rebuilding pinned Mathlib dependencies when last observed.
The combined audit was queued. No final exit result or new axiom-audit success
was observed before the working environment disappeared.

The reconstructed archive has its own file-integrity checks. Those checks do
not replace native compilation of the restored sources.

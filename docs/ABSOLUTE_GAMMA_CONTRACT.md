# Finite pointed aggregation and ordered coefficients

## Source and acceptance contract

Intake: Alain Connes and Caterina Consani, [arXiv:1502.05585v2](https://arxiv.org/html/1502.05585v2),
received through the user's GitHub-linked request on December 14, 2026.
Sections 2.2, 3.2 and 6.1 motivate the finite construction below. The paper's
Day smash, assembly map, hyperring quotient and spectral constructions are
distinct stronger targets. This contribution does not declare them implemented.

The implementation context is PR #527 at `200f40ae1e53d171092d12ccfdbe5fcbb2433777`,
over upstream main `73513a3e99bd421f234506da4eb17d75121ac39b`. The original
sixteen modules remain in that PR. The separate six-module twistor extension
from the previous scratch session was not published; its former queued build
and local checkout are no longer available. No successful check of that
extension is inferred from this reconstruction.

The root pins remain Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Validation evidence is recorded
at the end after the relevant checks finish.

## Mathematical carriers

* `FinPointed` is the category induced from native `Pointed` on
  `Option (Fin n)`, with `none` as the basepoint. Its morphisms are genuine
  basepoint-preserving maps.
* For an additive commutative monoid `A`, `H A` sends `n` to `Fin n → A`,
  pointed by the zero family. It is an actual native `CategoryTheory.Functor`.
* A generic partial map `f : α → Option β` acts on a finite family by
  `push f w j = ∑ i, if f i = some j then w i else 0`.
* Multiplicative compatibility is stated for arbitrary `Semiring A`.
  Multiplication need not commute; the external product retains `u i * v j`
  in that order.
* The seminorm layer uses native `RingSeminorm A` on a possibly
  noncommutative ring. It does not impose a complete normed topology on an
  algebraic carrier or assume a faithful representation.
* The probability layer uses finite `ℝ≥0` coefficient families with total
  mass at most one. Missing mass is assigned to an explicit cemetery point.

## Exact targets

### Functorial aggregation

For `f : α → Option β` and `g : β → Option γ`,

\[
g_* (f_* w)=(g\star f)_*w.
\]

Here `g ⋆ f` is precisely `fun i => (f i).bind g`.
Identity maps, zero families and additive coefficient maps have their
corresponding compatibility laws. Deletion is part of the construction.
Coordinate maps read a named coefficient; the fold map computes its finite sum.
The natural transformations induced by additive homomorphisms are constructed.

The recovery construction derives an additive coefficient homomorphism from a
natural transformation `H A ⟶ H B`, using its one-coordinate component and
the coordinate/fold maps. It constructs the actual equivalence
`(H A ⟶ H B) ≃ (A →+ B)`. No bundled `AddCommMonCat` embedding or full
semiring-to-Day-algebra theorem is asserted.

### Ordered external multiplication

For finite families,

\[
(u\boxtimes v)_{(i,j)}=u_i v_j.
\]

The target naturality law compares this product with the paired partial map.
It uses distributivity, without commuting the two coefficients. Associativity
and unit laws are stated on the actual finite indexed families. A concrete
matrix-unit example records the failure of unqualified exchange symmetry.

### Seminorm budgets

For a native ring seminorm `p`, define

\[
L_p(w)=\sum_i p(w_i).
\]

The target inequalities are

\[
L_p(f_*w)\le L_p(w),\qquad
L_p(u\boxtimes v)\le L_p(u)L_p(v).
\]

The unit family has budget at most one under the explicit hypothesis
`p 1 ≤ 1`. A budget ball is not asserted to be closed under arbitrary
addition. These are finite seminorm estimates, with no analytic completion
or stable-homotopy claim. They give a ring specialization of the coefficient
estimates in Proposition 6.1(i); the paper's module/radius part is a separate
target. The budget subtype itself is a native pointed functor with a natural
inclusion into `H A`.

### Probability and deletion

For nonnegative weights,

\[
\sum_i w_i
=\sum_j(f_*w)_j+\sum_{i:f(i)=*}w_i.
\]

Mass is preserved exactly when every deleted point has zero weight. In
particular, the normalized active face is not stable under every pointed map:
deleting a single point of weight one leaves active mass zero.

Define the completed distribution by

\[
\widehat w(*)=1-\sum_iw_i,\qquad \widehat w(i)=w_i.
\]

Under the budget hypothesis its total mass is one. Completion commutes with
ordinary total pushforward on the completed finite sets. Thus the basepoint
has a precise interpretation as retained discarded mass.

For example, active weights `(1/2, 1/3)` have cemetery weight `1/6`.
Keeping the first coordinate and deleting the second produces active weight
`1/2` and cemetery weight `1/2`. The deleted `1/3` is accounted for, and the
completed distribution still has mass one. No renormalization is required.

## Module and declaration map

| New mathematical owner | Main checked contract |
|---|---|
| `Categorical/FinitePointedGamma.lean` | `push_comp`, native `H`, coefficient natural transformations, coordinate and folding readouts. |
| `Categorical/FiniteGammaAdditiveRecovery.lean` | `naturalEquivAddHom : (H A ⟶ H B) ≃ (A →+ B)`. |
| `Categorical/FinitePointedGammaProduct.lean` | `push_external`, ordered associativity/unit laws, and a real matrix nonsymmetry witness. |
| `Categorical/SeminormGammaBudget.lean` | `mass_push_le`, `mass_external_le`, the kernel-sensitive zero criterion, `budgetH`, and `budgetInclusion`. |
| `Categorical/FinitePointedGammaProbability.lean` | Exact lost-mass accounting, its equality criterion, the deletion counterexample, and `complete_natural`. |
| `Canonical/FiniteGammaCoarseGraining.lean` | Direct identification with the existing `fiberWeight`, including its basepoint fiber. |

The separate `Categorical/FiniteGammaAcceptanceAudit.lean` command module
imports all six mathematical owners and checks declaration provenance and
transitive axiom dependencies. It is validation tooling, not an additional
mathematical application.

The additive reconstruction has three distinct steps. Naturality under
coordinate selection makes every component act coefficientwise by the same
one-coordinate function. Pointedness makes that function preserve zero.
Naturality under folding then makes it preserve finite sums. Thus an input
natural transformation is not assumed to be additive in advance.

## Existing owners reused or compared

| Existing owner | Source-level relationship |
|---|---|
| `Canonical/CoarseGraining.lean` | `fiberWeight` is the ordinary finite fiber sum. The separate `Canonical/FiniteGammaCoarseGraining.lean` adapter proves direct equality with that declaration, the retained/discarded decomposition, and conservation under no deletion. The measure-theoretic encoder dependency stays outside the algebraic core. |
| `Projective/Projective.lean` and `Projective/Normalize.lean` | Actual quotient by one common positive scalar, and normalization descended to that quotient. These supply an existing positive interior sector; they do not include zero or all pointed deletions. |
| `Probability/AitchisonFinite.lean` | Finite strictly positive subtype, CLR/softmax inverse identities and common log-shift invariance. |
| `Probability/BinaryAitchisonLogOdds.lean` | Exact binary CLR/logit conversion and Bayes odds identities. |
| `Core/ProjectiveSimplex.lean` | Native closed-simplex-to-projectivization map; the zero orbit still needs separate treatment for the full pointed construction. |
| `Canonical/FilteredGNSOperatorSeminormKernel.lean` | Constructs an operator `RingSeminorm` on the algebraic star direct limit. The new generic seminorm inequalities can accept such a seminorm without inventing a norm on its nonfaithful carrier. |
| `OperatorAlgebra/FiniteMatrixNoncommutativeWitness.lean` | Actual noncommuting matrix units used to retain the ordered operator content. |
| `Analysis/BanachProductLimit.lean` and `Analysis/OperatorRootLimits.lean` in PR #527 | Analytic Euler/Trotter/root limits with their own topology and completeness assumptions. Categorical finite aggregation supplies none of those assumptions automatically. |

## Distinctions preserved

`Canonical/GammaSemiring.lean` concerns a ternary gamma-semiring operation;
it is not an implementation of Segal's finite-pointed functor category.
`Spectral/Homotopy/Smash.lean` uses a product-of-carriers readout, not the
pointed smash quotient. `Spectral/Homotopy/EM.lean` uses a constant carrier
prespectrum; it is not the `H A` functor constructed here.

Pinned Mathlib supplies general Day-convolution machinery, but its native
`Pointed` category still lists monoidal structure as a TODO. Installing a
genuine pointed smash tensor with its coherence, and then a Day algebra
structure, remains separate mathematical work.

The quotient of a field-valued vector by all nonzero common field scalars
includes a zero orbit alongside projective space: a nonzero vector can be
annihilated by a fiber sum. For a proper subgroup of scalar units, the nonzero
orbits generally differ from full projective space.
For positive coefficients, normalization only applies when surviving total
mass is nonzero. Empty fibers and deleted mass must not be hidden by choosing
only strictly positive examples.

For noncommutative coefficients, arbitrary unit orbits do not automatically
support a descended external product. Central scalar units are a sufficient
additional condition; no arbitrary-unit quotient is asserted here.

The Day-smash colimit, filtered extension from finite subsets, and an analytic
Euler limit are three different constructions. Likewise a homotopy spectrum,
an operator spectrum, and a prime spectrum require different carriers.

## Validation

The six mathematical modules contain 48 named source theorems. The accepted
aggregate build completed successfully with 3,655 Lake jobs. The final new
owners emit no Lean warnings. The declaration audit checked all 111 owned
kernel constants, including 85 theorem constants after generated auxiliaries
are counted. It found only `propext`, `Classical.choice` and `Quot.sound` in
their transitive axiom dependencies. No owned axiom, unsafe declaration or
partial declaration was accepted.

Each of the six mathematical modules passed a separate `leanchecker --verbose`
replay with exit code zero, serially under the shared compiler lock. This
replays the selected modules with their imported dependencies; it is not a
fresh kernel replay of every Mathlib declaration or every historical repository
module. The original sixteen PR modules were unchanged by this addition and
retain the earlier verification record in `MONODROMY_OBSERVATION_RECOVERY.md`.

The strict staged proof gate passed for all seven new Lean files. The semantic
vacuity heuristic reported zero errors and five warnings for the following
small API laws: `toPartial_homOfPartial`, `toPartial_id`, `complete_none`,
`complete_some`, and `mass_zero`. Four expose definitional computations; the
last computes the seminorm sum of the zero family. They were reviewed and
retained. Consequently `--fail-on warning` exits 1, while `--fail-on error`
exits 0. No gate configuration was changed to hide those warnings.

The machine-readable [verification receipt](FINITE_GAMMA_VERIFICATION.json)
records the exact owner scope, source and configuration hashes, axiom summary,
kernel replay results and source-check outcomes. Publication additionally uses
the installed pre-commit and pre-push hooks on the exact committed tree; the
PR records those outcomes after execution.

### Reproduction

From an independent checkout at the repository pins, with its documented
dependencies and tracked hooks installed:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Categorical.FiniteGammaAcceptanceAudit
python3 tools/infra/run_locked_lean.py --wait-for-build-lock --exclusive-lock \
  lean/InfoGeometry/Categorical/FiniteGammaAcceptanceAudit.lean
```

The second command forces a fresh audit execution and emits the declaration
JSON lines even when Lake considers the build artifacts current. Lean's
`collectAxioms` computes transitive dependencies using imported summaries and
available checked bodies. The audit enumerates declarations by kernel module
ownership, rather than relying on namespace prefixes or a handpicked theorem
list.

For serial native kernel replays, use the same shared lock:

```python
import subprocess
from tools.build_lock import acquire_build_lock

owners = [
    "InfoGeometry.Categorical.FinitePointedGamma",
    "InfoGeometry.Categorical.FinitePointedGammaProduct",
    "InfoGeometry.Categorical.FinitePointedGammaProbability",
    "InfoGeometry.Categorical.SeminormGammaBudget",
    "InfoGeometry.Categorical.FiniteGammaAdditiveRecovery",
    "InfoGeometry.Canonical.FiniteGammaCoarseGraining",
]
lock = acquire_build_lock(None, "finite-gamma-kernel-replays", block=True)
try:
    for owner in owners:
        subprocess.run(["lake", "env", "leanchecker", "--verbose", owner], check=True)
finally:
    lock.release()
```

The stronger pending mathematical work remains the genuine pointed-smash
monoidal structure, its coherence and Day universal property, the bundled
algebra and assembly map, and the proposed arithmetic/physical applications.
No proof of Schanuel, topological cyclic homology construction, knot
invariant, or Unruh theorem is claimed by this finite extension.

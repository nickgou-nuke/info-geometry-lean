# Arnold flow, derivative pushforward, and Erlangen closure

**Status: 2026-12-01 source continuation; final native acceptance pending.**

## Intake and source provenance

The 2026-11-28 request proposes five maps: conjugation/pushforward, invariant
closure, adjoining invariants, scale separation, and infinitesimal bracket
closure. Its requested implementation is an actual Mathlib group action on
fields and one-parameter motions, a derivative compatibility theorem, and a
volume-invariant specialization of the Erlangen Galois closure.

The implementation baseline is current upstream main
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, observed through the live Git remote
on 2026-11-28. The initial GitHub branch snapshot was stale. Source recovery
began at `05b23a2133cc3daf6f477559acc7b09de5979a3f`, then task-owned changes were
transferred onto the newer main while preserving its other changes. Current
main contains the prerequisite smooth/Beltrami owners.
The reported background push `task-20007` is outside this checkout and is not
stopped, resumed, or treated as evidence of publication.

The 2026-12-01 continuation recovers the source published in
[PR #480](https://github.com/nickgou-nuke/info-geometry-lean/pull/480), commit
`a539d3aa5870b65e1587f5524ccc8298204fb633`, to complete native verification and
publish the resulting integration update. That earlier draft explicitly left
native verification pending. Its subsequent closure and local-integration note
are historical provenance, not evidence that these declarations were compiled
or merged into the published `main`. The live published baseline was checked
again on 2026-12-01 and remained
`e2aa23c786c63c8992e8936346ed5f7782e4e164`.

## Exact theorem contract

| Owner | Carrier and construction | Intended checked conclusion |
| --- | --- | --- |
| `ArnoldBeltramiSmoothFlow` | The existing physical flow homomorphism included in the smooth acting group | The four pre-existing declarations are moved verbatim, with unchanged fully qualified names, out of the broader information-geometry aggregation surface |
| `SmoothVectorFieldPushforward` | The existing subgroup of smooth real homeomorphisms; actual Fréchet derivative on fields `E → E` | A group action, preservation of smoothness, agreement with native inverse pullback, Lie-bracket naturality under the stated analytic hypotheses, and derivative equivariance of conjugated motions |
| `FlowConjugation` | An arbitrary monoid `T`, group `G`, and native homomorphism type `T →* G` | Conjugation action, stabilizer equal to image centralizer, family fixing subgroup equal to the centralizer of all time values, and actual orbit/coset equivalence |
| `FlowErlangenClosure` | An arbitrary group action on an explicit invariant carrier `X` | Native Galois closure on `Subgroup G`, preservation of fixed points, closed stabilizers, and closure bounds from common invariants |
| `ArnoldSDiffFlowErlangenClosure` | The existing smooth measure action and actual `smoothFlowHom s` | Generated volume-preserving motions have measure-action closure contained in SDiff; flow symmetry implies velocity symmetry; explicit restricted symmetry subgroup and quotient |

The central definitions and conventions are

\[
(g_*X)(y)=Dg(g^{-1}y)X(g^{-1}y),\qquad
(g\cdot\Phi)(t)=g\Phi(t)g^{-1},
\]

\[
\mathrm{cl}_X(H)=\operatorname{Fix}_G(X^H),\qquad
H_\Phi=\langle\Phi_i(t):i\in I,t\in T\rangle.
\]

The dependency order is the actual action laws, then stabilizers and fixed
points, then the native Galois closure, then its measure/Beltrami specialization.
The derivative theorem separately connects the two action carriers. A group
homomorphism with real time does not, by its type alone, assert continuity or
differentiability in time.

## Selecting the actions

Import the integration owner and explicitly select derivative pushforward:

```lean
import InfoGeometry.Canonical.ArnoldSDiffFlowErlangenClosure

open InfoGeometry.Canonical
open scoped VectorFieldPushforward
```

For a theorem using the conjugation action on motions, install its named
action in that theorem or section:

```lean
letI := FlowConjugation.flowConjugationAction
  (Multiplicative ℝ) (smoothDiffeomorphismSubgroup E)
```

Importing the owner alone leaves ordinary pointwise action on functions
available. The scoped scalar action and the group action use the same
derivative construction. The declaration-audit module also checks consumers
outside and inside the scope, composition, and both factors of the native
measure/field product action.

## Reuse and boundaries

The construction reuses Mathlib's `fixingSubgroup_fixedPoints_gc`, native
`ClosureOperator`, `MulAut.conj`, centralizers, stabilizer conjugacy, and
`orbitEquivQuotientStabilizer`. The older operator Erlangen owner requires a
semiring action; measures and fields are handled at the more general native
group-action layer without introducing a fictitious semiring structure.

The existing `measure_stabilizer_eq_comap` identifies the measure stabilizer
with the existing smooth volume-preserving subgroup inside the smooth group.
The existing `smoothFlowHom_fixes_volume` supplies volume invariance for the
concrete real Beltrami family. The generator is its already proved velocity,
using `hasDerivAt_flow`, rather than an assumed generator packaged into a new
structure.

The joint Beltrami result uses the actual product carrier
`Measure Space × (Space → Space)`. Closure of the time-image subgroup for
this action lies in the intersection of the volume stabilizer and the
velocity stabilizer. This does not identify that closure with the closure
computed using measures alone.

The following qualifications preserve the mathematical content of the intake:

* A common invariant gives `cl_X(H) ≤ Stab(x)`. Equality is not implied by the
  existence of one invariant. Closure always names its action carrier.
  This is an order-theoretic closure on subgroups. `Subgroup.closure` in the
  flow-family definition means the subgroup generated by the time maps.
  Neither operation asserts topological density or Lie-bracket generation.
* Adjoining invariants gives intersections of stabilizers. Contact,
  symplectic, isometry, and flow symmetry groups do not form an unconditional
  inclusion chain; the chosen tensors and volumes must be compatible.
* A flow centralizer fixes each time value. Setwise preservation of a
  distribution, reparametrization, and normalization of a subgroup are
  different claims and are not identified here.
* The actual measure orbit is not asserted to contain all fixed-mass smooth
  densities. The existing finite-nonzero-measure result excludes nontrivial
  mass scaling within that orbit. Lebesgue measure on the whole spatial
  carrier is not a finite measure.
* SDiff is a stabilizer, not generally a normal subgroup of all Diff. A
  Jacobian is generally a function-valued cocycle, not a scalar character.
  Existing log-Jacobian owners are not extended to a general exact sequence.
  The source subgroup preserves a measure, not an oriented volume form.
  Consequently no `det Dg = 1` criterion for arbitrary measures or arbitrary
  normed spaces is asserted. Even for finite-dimensional Lebesgue measure,
  orientation must be considered separately from absolute Jacobian. The
  concrete Beltrami flow already has its own proved determinant-one formula.
* Lie-bracket naturality does not prove global flow existence, accessibility,
  a Tanaka prolongation, a Lie groupoid, or a quotient manifold.
* With the usual bracket convention, the derivative of positive-time
  pushforward by the flow of `Y` is `[X,Y]`; the Lie derivative `[Y,X]` uses
  the opposite time convention. No infinitesimal-sign identification is
  silently inferred from the conjugated-generator theorem.
* A finite multiplication-closed carrier needs nonemptiness before identity
  and inverses can be inferred. Forward-time closure and group closure are
  distinct; the generic generated subgroup explicitly adjoins inverses.

## Literature convention

Khesin, Misiołek and Modin, [*Information geometry of diffeomorphism groups*](https://arxiv.org/html/2411.03265v1),
§3.3, Proposition 3.9 and Remark 3.10, distinguish the analytic principal-bundle
result from its orbit/coset description. Their pushforward convention uses
left cosets, matching the existing measure action here. The present Lean
construction proves the abstract action and stabilizer statements; it does
not add their tame Fréchet structures or Moser transitivity theorem.

## Current validation procedure

The reproducible entrypoint is
[`tools/quality/check_arnold_killing.py`](../tools/quality/check_arnold_killing.py),
used by the [scoped GitHub workflow](../.github/workflows/arnold-killing.yml).
It delegates native compilation to `check_operator_geometry.py` under the
shared build lock and validates the three in-source audit logs. Its fresh
run covers **50 repository modules**, with warnings treated as errors for
**18 selected changed owners**. It does not rely on the older operator
workflow's unrelated default owner list.

The 18 owners comprise the original 14 integration, audit, and aggregation
owners plus four prerequisites whose blanket Mathlib imports were narrowed:
`ExpectationRatioMetric`, `FiniteFisherRaoSquareRoot`,
`FiniteMatrixJacobiDerivative`, and `OperatorTraceShapeDecomposition`.
The full-matrix operator owner also uses the pinned notation import
`Mathlib.LinearAlgebra.Matrix.Notation`. These dependency repairs preserve
the mathematical contracts and do not change the Lean or Mathlib pins.
The source manifest records the exact module closure and source hashes.

For a fresh run, set `ARNOLD_MATHLIB` to the clean pinned Mathlib checkout,
`ARNOLD_LEAN` to its matching compiler, and `ARNOLD_QA_DIR` to the output
directory. Run from the repository root:

```bash
python3 tools/quality/check_arnold_killing.py \
  --mathlib "$ARNOLD_MATHLIB" \
  --lean "$ARNOLD_LEAN" \
  --work-dir "$ARNOLD_QA_DIR" \
  --base-ref e2aa23c786c63c8992e8936346ed5f7782e4e164
```

Every unselected local prerequisite must match its source blob at that
baseline. Before compilation, the wrapper changes one such prerequisite in
an isolated overlay and requires the precise baseline-mismatch rejection
before lock acquisition. This negative control exercises the checker's
repaired use of the effective `--owner` list. Neither that repair nor the
completed Git subprocess call disables dependency comparison. The wrapper
writes `arnold-killing-summary.json` only after a successful maintained
checker invocation and successful validation of all three audit logs.

With `--incremental`, matching prerequisite artifacts may be reused, but all
18 selected owners, including the audit modules, are recompiled with warnings
as errors. Such a replay must be identified as incremental. The GitHub
workflow uses a fresh source-closure run.

### Observed local progress

The maintained checker completed **44 of the 50 modules** before stopping at
operator proof elaboration errors. That invocation is not a PASS. The
pointwise-product proof was repaired and compiled on retry; two functional
chain-rule proofs then required a canonical real normed-space instance and
explicit function conversion. Those final repairs have been reviewed in
source and await native verification.

The current source also removes unused assumptions and unreachable tactics
from `ExpectationRatioMetric` and unused completeness assumptions from two
reverse/algebraic bridge lemmas. Earlier compiled artifacts therefore do not
certify the final source snapshot. A fresh scoped CI run checks the complete
50-module dependency closure, including all affected descendants, and treats
warnings in the 18 selected owners as errors.

Local compilation is serialized by the shared build lock. At draft
publication, other repository work occupied that lane. No foreign build was
stopped or lock removed. The draft is published under the previously
authorized exception to the full pre-push gate; final native acceptance and
the complete repository gate remain separate outstanding checks.

### Native declaration audits

Each audit enumerates declarations from its explicit owner array, including
private and generated declarations, and rejects owned axioms, unsafe/partial
declarations, and transitive axiom dependencies outside `propext`,
`Classical.choice`, and `Quot.sound`.

The new `ArnoldSDiffFlowErlangenAudit` and `OperatorKillingErlangenAudit`
also compile independent consumer examples and suppress their success
summary after an earlier elaboration error. The existing
`ArnoldDensityContactDeclarationAudit` performs declaration enumeration;
it does not contain those independent consumers. Acceptance requires a
successful native process exit and validation of the expected owner array,
declaration-count consistency, and final summary for every audit. A printed
summary alone is insufficient. These are in-source audit targets, whose logs
are checked separately from the shared checker's optional `--audit` mode.

## Draft validation record

**Final native acceptance is pending.** These observations distinguish
completed checks from checks still required for the current source.

| Receipt | Recorded result at draft publication |
| --- | --- |
| Lean / Mathlib | `v4.34.1` / `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| Compiler release archive | SHA-256 `47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4` verified before extraction |
| Maintained checker | 44 of 50 modules completed on an intermediate source snapshot; invocation stopped at operator proof errors |
| Remaining operator dependency chain | Six modules require native acceptance after the latest repairs |
| Independent semantic/API review | Completed; no weakening of the mathematical contracts identified |
| Changed-prerequisite negative control | PASS: modified prerequisite rejected before native compilation and lock acquisition |
| Final source and strict owner replay | Pending; dedicated CI checks the complete closure and all 18 selected owners |
| Staged proof-integrity gate | Enforced by the normal commit hook; its publication result is recorded in the PR |
| Root path-package preflight | BLOCKED: Stacks, HomotopyHypothesis, and GIFT gitlinks are uninitialized; Atlas is a missing untracked path dependency |
| Root aggregation / complete pre-push gate | Not passed; outside the focused checker and still required for final repository acceptance |

| Native audit | Owner modules | Observed declarations | Result and applicability |
| --- | --- | --- | --- |
| `ArnoldSDiffFlowErlangenAudit` | 5 | 79 | PASS, including a strict isolated replay; these Arnold owners are unchanged by the subsequent repairs |
| `OperatorKillingErlangenAudit` | 6 | Not yet measured | Pending native execution after the operator dependency chain |
| `ArnoldDensityContactDeclarationAudit` | 17 | 547 | PASS before the final metric cleanup; replay against current dependencies is pending |

The successful Arnold audit observed exactly `propext`, `Classical.choice`,
and `Quot.sound` as its transitive axiom union. The audit scopes overlap;
their totals are not a deduplicated declaration count. Earlier logs and
source/artifact checkpoints are intermediate evidence, not a success receipt
for the final snapshot. Neither a full maintained `result.json` nor an
`arnold-killing-summary.json` PASS has been produced for this update.

The workflow uploads native logs, manifests, summaries, and selected source
snapshots even on failure. Publication commit, tree identity, remote-head
readback, and later CI outcomes are recorded in the PR after publication.

`InfoGeometry.All` is wired to the implementation but lies outside the
focused 50-module compilation surface. Scoped native acceptance does not
discharge the root aggregation or whole-repository pre-push gate. All
mathematical hypotheses and scope exclusions above remain in force.

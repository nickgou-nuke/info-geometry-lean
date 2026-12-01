# Triaxial affine coordinates and the anharmonic action

## Intake and source authority

The intake is the user's Bulgarian proposal for
`Canonical.TriaxialNuclearTripodBridge`, received on 2026-11-29. Its finite
algebraic targets are the normalized ratio `(b-a)/(c-a)`, an affine asymmetry
readout, all six axis permutations, and closure under composition. Its
additional claims concern nuclear maximal triaxiality, Ray's parameter,
moduli spaces, and an empty axiom dependency list.

The independent implementation checkout starts at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, on
`feat/triaxial-anharmonic-action`. The earlier dephasing publication is a
separate change and is not incorporated into this branch.

The source proposal's final formula is retained here as the rejected claim:

```text
R(b,a,c) = 1 - R(a,b,c)^(-1).
```

For `(a,b,c)=(0,2,3)`, the left side is `-2` and the proposed right side is
`-1/2`. The correct expression is `lambda/(lambda-1)`. The midpoint test
`(2,5,8)` does not detect this error, because both expressions equal `-1`
when `lambda=1/2`.

## Existing owners

- `Geometry.AnharmonicPunctures` already owns the punctured complex carrier,
  exchange and inversion permutations, involutions, braid relation, and
  order-three relation, followed by separate analytic and modular statements.
- `Geometry.AnharmonicSixPermutations` already proves multiplication and inverse
  closure of six explicit words, identifies the generated subgroup, and proves
  its cardinality is six by evaluation at `3`.
- `Projective.CrossRatio` owns the existing four-point scalar cross-ratio.
- `Projective.ThreePointLogarithmicForms` owns a homogeneous cross-ratio from
  Pluecker minors, the `(0,z,1,infinity)` coordinate, and separate native
  logarithmic-form statements.
- `Nuclear.NuclearGammaSpectroscopy.momentOfInertia_pi_div_six_triaxial`
  describes a different physical condition: two equal side moments and a
  larger intermediate-axis moment. `Nuclear.ChiralPRM.TriaxialMoments` does
  not supply pairwise distinctness.

The bounded source audit used GitHub indexed search, the full tracked filename
inventory, and local searches of the materialized geometry, projective,
canonical, algebra, and core owners. No existing exact declarations named
`triaxialCrossRatio` or `raysAsymmetryParam` were found. This is not a claim
that every archived transcript or external reference was searched.

## Acceptance contract

### Generic algebraic carrier

For a field `K`, use the subtype `{z : K // z != 0 and z != 1}`. Extract the
existing exchange/inversion algebra to a generic owner and specialize the
existing complex public API to it. Preserve the existing complex analytic and
modular statements and their signatures.

For an injective triple `v : Fin 3 -> K`, define

```text
normalize(v)(i) = (v(i)-v(0))/(v(2)-v(0)).
```

Prove normalization compatibility with reindexing. Construct an actual native
`MulAction (Equiv.Perm (Fin 3)) (Punctured K)` using inverse precomposition of
the normalized triple `(0,lambda,1)`. Obtain its permutation homomorphism from
`MulAction.toPermHom`. Composition must follow from this construction, rather
than from a conjunction of six pointwise equations.

### Correct six expressions

Assume `a`, `b`, and `c` are pairwise distinct and set `lambda=(b-a)/(c-a)`.

| Reordered triple | Expression |
|---|---|
| `(a,b,c)` | `lambda` |
| `(c,b,a)` | `1-lambda` |
| `(a,c,b)` | `lambda^(-1)` |
| `(b,c,a)` | `(lambda-1)/lambda` |
| `(c,a,b)` | `(1-lambda)^(-1)` |
| `(b,a,c)` | `lambda/(lambda-1)` |

The exact orbit is a set of these values; the statement must allow repeated
values. Over characteristic-zero fields, evaluate at `3` to prove faithfulness
and use native `MonoidHom.ofInjective` for an isomorphism with the image. Keep
that hypothesis separate from the arbitrary-field action.

### Triaxial coordinate and boundaries

Connect the ratio to the existing homogeneous four-point coordinate with
columns `(a,1)`, `(b,1)`, `(c,1)`, `(1,0)`. Use a neutral name for
`(2*b-a-c)/(c-a)`: it is an affine inertia-gap readout. Prove its relation
`kappa_I=2*lambda-1`, its zero condition, and the midpoint equivalence with
the additional assumption `2 != 0`.

Retain the real equal-gap `(2,5,8)` example and a regression away from the
midpoint. Distinguish the six group elements from the three-element orbit at
`lambda=1/2`. The action on points is not faithful over every field: the
punctured domain over `ZMod 2` is empty and over `ZMod 3` has one point.

## Interpretation ledger

| Intake claim | Disposition |
|---|---|
| Six rational axis-relabeling formulas | Correct after repairing the last formula and comments |
| Closure under composition | Construct a native action/homomorphism; the existing complex six-word closure is reused |
| Six distinct values at every point | False; the real midpoint has a nontrivial stabilizer |
| Faithful `S3` action over every field | False for small finite fields; restrict the faithfulness theorem |
| `(2,5,8)` characterizes maximal nuclear triaxiality | Only the equal-gap arithmetic fact follows |
| The raw-inertia expression is standard Ray asymmetry | Incorrect without changing the input convention |
| `M_(0,3)` is the three-punctured sphere | Incorrect: `M_(0,3)` is a point; the punctured curve is `M_(0,4)` |
| Nuclear configuration space is this orbifold | Open: a physical equivalence relation and quotient construction are absent |
| Tactic names imply an empty axiom list | Incorrect; inspect actual declaration dependencies |

NIST defines Ray's parameter as `(2*B-A-C)/(A-C)` for rotational constants
proportional to inverse inertias. For inertias `(2,5,8)`, that convention gives
`-3/5`, whereas the raw-inertia gap readout gives zero. Sources:

- https://physics.nist.gov/PhysRefData/MolSpec/Hydro/Html/equations.html
- https://cccbdb.nist.gov/convertmomintx.asp

For the distinction between the two moduli spaces, see Dijkgraaf's primary
lecture notes, section 5.3, equations (5.33)-(5.34):
https://arxiv.org/html/hep-th/9703136v1 . No scheme, stack, orbifold,
configuration-manifold, global logarithm, Riccati, or nuclear-dynamics theorem
is inferred from the finite coordinate identities.

## Verification plan

Keep Lean `v4.34.1` and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612` unchanged. Use the maintained
focused wrapper against canonical repository sources, under the shared build
lock. Compile the new generic action, the triaxial bridge, and the affected
existing complex owners and audit. Independently review the final statements,
run the executable declaration audit and source/debt/semantic gates, and record
actual warnings and axiom dependencies. No additional axioms, proof holes,
unsafe proofs, or `native_decide` are permitted.

## Implemented owners

- `Geometry.AnharmonicField` owns the generic punctured subtype, normalization
  compatibility, the native action and permutation homomorphism, its six-value
  orbit, its generated image, and characteristic-zero faithfulness.
- `Canonical.TriaxialNuclearTripodBridge` specializes the existing homogeneous
  cross-ratio and proves the corrected formulas, affine-gap identities, and
  real/rational/finite-field boundary examples.
- `Geometry.AnharmonicPunctures` specializes the generic carrier and generators.
  Its existing public mathematical statements and analytic/modular proof bodies
  are preserved. Explicit noncommutativity witnesses for the existing modular
  generators and the native integer matrix carrier are added at the end.
  Transparent carrier aliases and generic projection/application simp lemmas
  preserve the existing midpoint audit without editing that audit.
- `Geometry.AnharmonicSixPermutations` retains its existing six-word subgroup.
  Its new `axisPermEquivAnharmonicGroup` identifies that subgroup with native
  `Equiv.Perm (Fin 3)`. The private braid proof explicitly uses `Equiv.ext` to
  avoid descending through the now-transparent subtype during extensionality.
- `Canonical.TriaxialAnharmonicAudit` inspects every declaration owned by the
  four mathematical modules above and the two reused cross-ratio owners.

## Recorded focused verification

The final integrated build passed with the unchanged toolchain and pins:

```bash
python3 verification/clifford-peirce-walsh/check.py build \
  InfoGeometry.Canonical.TriaxialAnharmonicAudit \
  InfoGeometry.Geometry.AnharmonicSixPermutationsAudit
```

This maintained package uses canonical `lean/` sources, the same pinned
Mathlib, and the shared compiler lock. The old six-permutation audit is
unchanged. Its midpoint example and noncommutativity example both elaborate.

The executable ownership audit reports:

| Mathematical owner | Declarations, including generated/private |
|---|---:|
| `Geometry.AnharmonicField` | 72 |
| `Geometry.AnharmonicPunctures` | 66 |
| `Geometry.AnharmonicSixPermutations` | 37 |
| `Canonical.TriaxialNuclearTripodBridge` | 23 |
| `Projective.CrossRatio` | 22 |
| `Projective.ThreePointLogarithmicForms` | 29 |
| **Total** | **249** |

It also finds **195 theorem declarations including generated theorems**, checks
**27 required substantive declarations**, and prints
`AUDIT_SUCCESS: 6 owners`. These totals include reused declarations; they are
not counts of newly authored theorems.

The actual transitive axiom union is
`[propext, Classical.choice, Quot.sound]`. There are no added axioms or proof
holes in the audited owners. An empty axiom dependency list is not claimed.

Final changed owners compile without warnings. Replayed warnings originate in
unchanged dependencies `AmplituhedronBostConnesSynthesis`, `SplitQ11`,
`HypercomplexTriad`, and `SplitAtomInvolutions`.

The focused result does not claim a whole-repository default-target build.
A first independent root-wrapper attempt stopped during package configuration
because `external_refs/Stacks` was absent, before elaborating these targets.
Root-package publication checks are a separate validation surface.


## Independent source review and heuristic disposition

Independent semantic review accepted the exact carrier, normalization-based
composition, image identification, field hypotheses, counterexamples, and
physical scope. A separate QA agent independently built the focused targets
and directly re-elaborated both audit commands after the final two
noncommutativity witnesses were added; the unchanged old audit printed all
nine expected axiom reports. The final independent run reconciled exactly
249 declarations, 195 theorem entries, 27 required declarations, and the
three foundational axioms, rejecting missing or duplicate audit markers.
Both direct audits were warning-free, and the independent staged proof gate
returned exit 0. Source hashes, index agreement, and unchanged
root/focused pins were checked independently.

The source-debt scan found zero `sorry`, `admit`, or declared-axiom gaps. The
semantic-vacuity scan with `--fail-on error` returned zero errors and ten
warnings. The additional warning-count regression gate returned **FAIL**:
eight warnings are new, with seven in the generic owner and one in the bridge.
This machine result is retained; semantic review does not relabel it a pass.

The eight findings are `exchange_val`, `inversion_val`,
`exchangeEquiv_apply`, `inversionEquiv_apply`, `axisAction_val`,
`axisPermHom_apply`, `coordinate_embed`, and `triaxialCrossRatio_swap_last`.
The first six expose actual projections/applications; the last two establish
normalization recovery and the inverse/division identity. The nontrivial
composition, orbit, image, and faithfulness theorems remain independently
proved. These are interface facts, not assumptions or substitutes for the
requested conclusions. Source review confirms explicit substantive uses of
`axisPermHom_apply`, `coordinate_embed`, and `triaxialCrossRatio_swap_last`;
it does not claim a proof-term dependency trace for every registered simp
lemma. The two preexisting warnings concern `CMat2` and
`cartanCoefficient_commute`. No heuristic pattern, gate, or proof tactic was
changed to conceal these findings.

The mandatory staged gate initially requested an explicit noncommutativity
witness for the existing `Matrix (Fin 2) (Fin 2) Int` products. The module now
constructs that witness using its existing modular S and T. Their products
have different `(0,0)` entries, zero and one. The staged proof gate passes
with the native carrier witness present; it was not disabled or bypassed.

## Root-package availability and publication boundary

Exact source restoration inspected all 25 root manifest packages, verified or
restored 24, and left root pins and gate inputs unchanged. Stacks was restored
at the recorded gitlink `012108f61d7f92a6ffc35ec3f263b6da5d438125`,
HomotopyHypothesis at `6766fc567cfbf82a49843c698826c0d6aa47f7b5`, and Atlas
at the exact revision recorded in the tracked bootstrap script,
`34ffed396f376454c1a9b297f3fd74c5c801fb50`.

GIFT's recorded gitlink is
`e6f3c3ac2140c2324fb2ae029c32233e73aa5e92`. Fetching that exact revision
from the configured origin returned `upload-pack: not our ref`. A bounded
GitHub exact-commit search also returned no match. No replacement revision or
stub configuration was selected.

The maintained read-only command `python3 tools/infra/ci_bootstrap.py paths`
returned exit 1: GIFT lacks its authentic configuration/valid checkout, and
Atlas remains an untracked path dependency despite its restored source bytes.
Stacks, HomotopyHypothesis, and the tracked InfoGeometryCore package pass that
path/provenance check. This is an availability/provenance result, not a Lean
compilation failure in the new mathematical owners.

### Completed mandatory pre-push verification

After the shared build lock became available, the unchanged `.githooks/pre-push`
completed with exit 0 on implementation commit
`bfcb93e419820f08760f624b06e7063a07a612fb`. Both root-package gate invocations
compiled the five changed Lean targets successfully (3216 jobs), reconciled
the declaration audit above, and passed the scoped debt, semantic-content,
and tracked-source checks. No hook, gate, dependency pin, or Lean source was
changed to obtain this result.

Both invocations ran in **incremental mode**. Although the hook labels its
second invocation "full root-package quality gate", it invokes the gate without
`--full`, whose default remains incremental. This result certifies the actual
mandatory hook for this change; it does not certify a whole-repository
default-target build.

The earlier path/provenance findings are a separate validation surface. Lake
explicitly selected the existing `lakefile.lean`, which has no GIFT requirement;
GIFT is declared in the alternate `lakefile.toml` and root manifest. The restored
Atlas source loads for the active configuration. The pre-push hook does not run
`ci_bootstrap.py paths`, so its success does not establish that the GIFT source
or Atlas provenance issue is resolved. The separate semantic warning-count
regression result recorded above likewise remains **FAIL**.

Repository policy requires explicit authorization for dependency changes.
Generated logs, diagnostic candidates, caches, and dependency restoration
output remain outside the source change.

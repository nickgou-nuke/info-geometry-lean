# Cayley–Dickson equivariance: source contract

## Intake and baseline

This task compiles the three user-supplied texts dated 2026-12-08 against
`nickgou-nuke/info-geometry-lean` at
`e2aa23c786c63c8992e8936346ed5f7782e4e164`. The original uploads remain the
intake records; their claims of verification are not compiler evidence.

| Upload | SHA-256 |
|---|---|
| `Pasted text(20261208-174102).txt` | `a9d26a05e49fb9197891b0689d30f9d81c91bec1fbf69c0374cd76decc70761a` |
| `Pasted text (2)(20261208-174117).txt` | `e61f9ef9134ddea9bc9f5e3efe86a689aa61a0116e894e09f0345de2d36999ca` |
| `Pasted text (3)(20261208-174336).txt` | `ef97a124cb07dee6434d8f0277ff4c00feedfdd981f45a239b296eb7b706e831` |

The first upload describes a different checkout, `9f704dd529`. Its owner
inventory must therefore be checked against this baseline. This change is
independent of the Lifshitz formalization in PR #515.

## Actual carriers and conventions

`Canonical.AlbertCayleyDickson.AlbertStep F A γ` requires a commutative
coefficient ring, an associative base ring with star, and an `Algebra F A`.
It has explicit multiplication and conjugation, and no doubled ring instance:

```text
(p,q) ⋅ (r,s) = (p*r + γ • (star s*q), s*p + q*star r)
conj(p,q) = (star p,-q).
```

The same owner's `SplitQuaternion.OpCayleyDickson A` has a different explicit
operator product:

```text
cdMul Ω (x,y) (X,Y) = (x*X + Ω*(Y*star y), star x*Y + X*y).
```

The proposed uploaded `OpCD` puts the operator between the lateral factors
and uses the scalar owner's lateral convention. It is not the existing
`cdMul`. This change neither replaces that operation nor installs an
associative ring instance on its carrier.

## Theorem targets and dependency order

1. Construct ordinary equivalences on the existing carriers from native base
   equivalences. Prove compatibility with the explicitly named operations.
2. For the operator owner, construct the right lift
   `L(φ,u)(x,y) = (φ x, φ y*u)`. Derive its product defect before restricting
   `u` to a native Mathlib unitary. The exact general covariance criterion is
   `∀ b, φ ΩA * b = ΩB * (b * (u * star u))`.
   A unitary lift transports parameter `Ω`
   to `φ Ω`; no commutativity of `u` or self-adjointness of `Ω` is needed.
3. Prove conjugation reversal for all pairs exactly when `Ω` is self-adjoint
   and central. Record the full ordered defect on arbitrary operators.
4. Prove the associator readout on the generator and two embedded elements.
   Reuse `Algebra.AssociativityObstruction` to exclude an injective
   multiplicative map into any associative semigroup when the base has a
   noncommuting pair.
5. Relate the two existing doubled conventions by `(p,q) ↦ (p,star q)` at
   `Ω = algebraMap F A γ`. Prove product, conjugation, and grading transport.
6. Use native unitary conjugation and the right lift to obtain a chiral
   action on the operator owner. Prove a coordinate intertwiner with the
   existing associative twin-block action under explicit unitary hypotheses.

## Reused owners

- `Canonical/AlbertCayleyDickson.lean`: both doubled carriers, products,
  conjugations, base embeddings, generator, and grading involutions.
- `Algebra/AssociativityObstruction.lean`: generic obstruction to injective
  multiplicative representation of nonassociative products.
- `OperatorAlgebra/AssociativeOperatorZornCartanPeirce.lean` and
  `Physics/OperatorZornMatrixAlgebra.lean`: actual associative block carrier,
  matrix transport, star, and Peirce decomposition.
- `OperatorAlgebra/SL2CTwinWeylZornAction.lean`: `SL(2,ℂ) × SL(2,ℂ)` adjoint
  congruence action. Its `act_mul` is an action-composition law, not a theorem
  that arbitrary congruence preserves block multiplication.
- Native Mathlib `StarRingEquiv`, `AlgEquiv`, `unitary`, and
  `Unitary.conjStarAlgAut`: base maps and certified inverses.

## Rejected identifications and remaining boundaries

- A left congruence-twist theorem for the uploaded sandwich product does not
  prove a theorem for the existing left-placed operator product.
- Self-adjointness of a noncentral operator does not suffice for universal
  conjugation reversal on the existing product.
- General `SL(2,ℂ)` adjoint congruence is not similarity; they agree on the
  unitary subgroup used by the bridge.
- A metric-isometry subgroup is not automatically the complete subgroup
  preserving a product or adjoint. Central diagonal unitaries act trivially
  in the new action; no maximality or faithfulness claim is made. The
  uploaded similarity proposal also admits common central conformal factors;
  that observation is not asserted for general Lorentz congruence.
- The associative block and nonassociative doubled products remain distinct.
  The row projection is generally neither multiplicative nor star-preserving.
  A coordinate intertwiner is not an algebra embedding or equivalence.
- The named `AlbertStep.norm` uses `q * star q`, while the existing
  product-conjugate readout uses `star q * q`. The coordinate bridge preserves
  the product and conjugation, not an unstated equality of these two readouts.
- The uploaded recursive `ScalarCD`/`CDTower` introduces separate generic carriers
  and assumes a nonassociative base. Existing `AlbertStep` requires an
  associative `Ring A`; `CayleyDicksonIter` only iterates supplied maps. No
  general four-stage nonassociative tower is constructed by these owners.
- The proposed integer-parameter defect chain is a separate theorem target,
  not a consequence of equivariance. Claims of a strict first failure at each
  stage would also require hypotheses on the starting algebra.
- No Koszul tensor equivalence, infinite limit, analytic completion, or
  physical classification follows from these finite algebraic maps.

## Validation plan

Preserve Lean 4.34.1 and Mathlib
`d13f23b723b8a846827a245b89c10fc7d3f11612`. Use an independent minimal package
with byte-identical copied source and the shared build lock. Run focused
builds, new-declaration axiom inspection, staged proof and semantic checks,
independent mathematical review, and separate QA acceptance.

Root-package validation remains a distinct gate: the pinned Stacks,
HomotopyHypothesis, Atlas, and GIFT path packages are absent from this checkout.
No isolated result will be reported as a successful `InfoGeometry.All` build.

## Implemented theorem surface

| Module | Main declarations | Inventory |
|---|---|---|
| `Canonical/AlbertStepEquivariance.lean` | `mapEquiv_mul`, `mapEquiv_conj`, identity/composition/inverse and projection laws; `scalarCoordinateEquiv_mul`, `_conj`, `_grading`, and naturality | 23 theorems, 2 definitions |
| `Canonical/OperatorCayleyDicksonEquivariance.lean` | `cdRightLift_mul_defect_x`, `cdRightLift_mul_iff`, `cdRightLift_mul`, `cdRightLiftEquiv`, `cdRightLift_comp`; `cdConj_mul_defect`, `cdConj_mul_iff`; `cdAssociator_generator_embed`, `cd_no_injective_mul_map_of_noncommuting` | 21 theorems, 2 definitions |
| `OperatorAlgebra/CayleyDicksonChiralAction.lean` | `chiralEquiv_mul`, `_mul_of_fixed_twist`, `_comp`, `_central_diagonal`; `chiralBlockDiagonal_isometry_iff`, `chiralBlockEquiv`; `cdRow_chiralBlockEquiv`, `act_eq_chiralBlockEquiv`, `act_preserves_block_mul_of_unitary`, `cdRow_act_of_unitary` | 17 theorems, 5 definitions |

The operator declarations extend the existing
`InfoGeometry.Canonical.AlbertCayleyDickson.SplitQuaternion` namespace.
The scalar declarations use
`InfoGeometry.Canonical.AlbertCayleyDickson.AlbertStepEquivariance`;
the chiral declarations use
`InfoGeometry.OperatorAlgebra.CayleyDicksonChiralAction`.
All three modules are exposed through `InfoGeometry.All`.

The principal dependency chain is the raw right-lift calculation, its exact
covariance criterion, the unitary specialization, and then the chiral
equivalence. The existing block ring and star supply a separate native unitary
conjugation equivalence. The final row-intertwining theorem connects these two
constructed actions. The scalar coordinate bridge and associativity
obstruction have their own explicit owner dependencies.

## Executed validation: accepted with limited scope

Independent A-A source review and separate QA-A acceptance both passed for the
stated finite algebraic scope on 2026-12-08. The unchanged owner baseline was
built first. The final three-module closure contains 18 repository modules;
every selected source matches its checkout/index/isolated-package bytes.

| Check | Observed outcome |
|---|---|
| Existing 15-owner baseline, maintained locked Lake wrapper | Exit 0 |
| Combined build of all three new modules | Exit 0 |
| Fresh checks of each new file with `-DwarningAsError=true` | All three exit 0; no new compiler warnings |
| Exhaustive declaration inventory and native `#print axioms` audit | 70 of 70 declarations checked; no missing or unexpected declarations |
| Axiom classification | Only `propext`, `Classical.choice`, and `Quot.sound` occur; no disallowed dependency |
| Strict OpenGauss screener and refute; GATE_4 review | All exit 0 |
| Scoped source-debt and semantic-content audits | Exit 0; complete coverage, zero findings |
| Semantic-vacuity gate at error threshold | Exit 0 |
| Semantic-vacuity gate at warning threshold | Exit 1; 11 explicitly reviewed advisories |
| Older per-file vacuity linters | Exit 0; two bare-simp advisories retained |
| Strict staged proof gate and whitespace check | Exit 0 |

The eleven semantic-vacuity advisories comprise eight definitional projection
or equivalence-application lemmas, plus the lateral covariance calculation,
the left-twist commutator readout, and multiplication preservation transported
through the constructed native block equivalence. Both independent reviewers
read the exact statements and proofs and accepted their use. They are reported
as heuristic advisories, not as a zero-warning heuristic result. The unchanged
baseline emitted 92 existing linter/deprecation messages; those owners were
not rewritten by this change.

Reproduction commands, run in the independent package with the exact pins and
real copies of the 18-module source closure:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock \
  InfoGeometry.Canonical.AlbertStepEquivariance \
  InfoGeometry.Canonical.OperatorCayleyDicksonEquivariance \
  InfoGeometry.OperatorAlgebra.CayleyDicksonChiralAction

python3 tools/infra/run_locked_lean.py --exclusive-lock --check-files \
  lean/InfoGeometry/Canonical/AlbertStepEquivariance.lean \
  lean/InfoGeometry/Canonical/OperatorCayleyDicksonEquivariance.lean \
  lean/InfoGeometry/OperatorAlgebra/CayleyDicksonChiralAction.lean \
  -- -DwarningAsError=true

python3 tools/infra/run_locked_lean.py --exclusive-lock \
  lean/CayleyDicksonAxiomAudit.lean
```

The generated audit imports the three modules and runs `#check` and
`#print axioms` for all 61 theorems and nine definitions. The selected-package
configuration uses the unchanged root Mathlib checkout as a normal path
dependency; its `.lake` directory and generated outputs are independent.
No root dependency or toolchain pin was changed.

| Verified source | SHA-256 |
|---|---|
| `Canonical/AlbertStepEquivariance.lean` | `e943462e7dadcf316fe86a17e0c0d437476ac46d1b6f782f4d11093520b6fe78` |
| `Canonical/OperatorCayleyDicksonEquivariance.lean` | `1842e54cdbb1a5dd4e2aced1ce4861d32026a1868e8e7edae56b762a437b79b7` |
| `OperatorAlgebra/CayleyDicksonChiralAction.lean` | `8960791993e63bf2348ac69e946c887b1f85f5190be76c332d73e7411ee6c69b` |
| `InfoGeometry/All.lean` (source integration only) | `34f52583a03b46d71911a67cab08f8f2bf344313349c92a73ee1620c898170fb` |

`InfoGeometry.All` received static import/integration checks, not a successful
native root build. The root manifest still requires absent paths
`external_refs/Stacks`, `external_refs/homotopy-hypothesis-lean4`,
`external_refs/atlas-lean`, and `external_refs/gift-framework-core`.
Whole-root compilation and publication-gate acceptance remain unestablished.

## Search coverage

Independent owner review searched all tracked Lean sources at the baseline,
including the sparse-omitted `src/` tree through Git objects. Of 48 hits for
the doubled-carrier/defect vocabulary, 26 were in `lean/` and 22 in `src/`.
Nineteen `src/` hits were byte-identical mirrors; the remaining three were
read separately and did not add the missing equivalence lifts. The quoted
`Algebra/Z2GradedKoszulTensor.lean` and
`Clifford/Cl55KoszulSuperalgebraBridge.lean` do not occur at this baseline.
Existing graded tensor and adjoint owners were identified, but no new theorem
here consumes them; a vocabulary match is not a dependency edge.

The chosen import union contains 15 unchanged repository modules before the
three new modules are added. It imports Mathlib but none of the missing root
path packages. Source availability and compiler acceptance are separate checks.

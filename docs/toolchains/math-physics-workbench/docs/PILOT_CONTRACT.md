# Pilot: generic Peirce corners and grading

## Exact source and mathematical claim

Use published InfoGeometry revision
`e2aa23c786c63c8992e8936346ed5f7782e4e164`, owner
`lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean`.
The carrier is an arbitrary associative ring `B`, expressed as `[Ring B]`.
The hypothesis is an element `P : B` satisfying `hP : P * P = P`.

With `Q = 1 - P`, the upper and lower corners are `P * X * Q` and `Q * X * P`.
Define the even projection `E(X) = P*X*P + Q*X*Q` and the odd projection
`O(X) = P*X*Q + Q*X*P`. The selected source declarations provide proof bodies for:

- Products of two upper corners, or two lower corners, vanish.
- `E(XY) = E(X)E(Y) + O(X)O(Y)` and
  `O(XY) = E(X)O(Y) + O(X)E(Y)`.
- `E` and `O` are complementary idempotent additive projections.
- `P*[P,X]*P = 0` and `[P,[P,X]] = O(X)`.

Source declarations are `conePlus_mul_conePlus`, `coneMinus_mul_coneMinus`,
`evenGrade_add`, `oddGrade_add`, `evenGrade_mul`, `oddGrade_mul`,
`grade_projection_laws` and
`projection_commutator_geometry`, all in namespace
`InfoGeometry.OperatorAlgebra.PeirceSpine`.

## Dependency map

| Existing Mathlib import | Role |
|---|---|
| `Mathlib.Algebra.Ring.Idempotent` | Ring/idempotent infrastructure |
| `Mathlib.Tactic.Abel` | Additive normalization |
| `Mathlib.Tactic.NoncommRing` | Noncommutative polynomial normalization |
| `Mathlib.Algebra.Module.Defs` | Scalar-action vocabulary used by the local normalizer |

This owner has no direct InfoGeometry imports. It is a bounded first migration
candidate, although import compatibility and proof behavior still require actual
compilation at the target revision.

## Contribution contract and remaining gap

The port preserves the arbitrary ring carrier and exact idempotent hypothesis.
It introduces no complex scalars, topology, positivity, inverse-existence claim,
physical field equation or continuum-limit claim. Generic upstream naming may
differ from InfoGeometry’s physics terminology; retain explicit aliases or
bridge lemmas downstream where needed.

The smallest open task is to inspect the destination’s current idempotent and
graded-algebra APIs, identify which selected statements are genuinely missing,
and restate those statements using its native conventions. Search both Mathlib
and TauCeti before opening a contribution. Existing equivalent lemmas should be
reused. Review decides the home: Mathlib for broadly reusable algebra, TauCeti
for accepted integrated mathematical development, with physics interpretation
remaining downstream. A roadmap entry records this bounded gap, source link,
proposed declarations, dependencies and acceptance checks; it does not claim
maintainer agreement or completed migration.

## Migration and acceptance checklist

1. Generate a source packet and inspect its revision, source digest and four
   boundary imports. The packet carries no proof-validation status.
2. Keep the 4.34.1 source checkout intact. Use an independent target checkout
   with one exact 4.36 compiler and compatible dependency manifest, or the
   destination’s required current contribution toolchain.
3. Build the original owner, then the minimal port and a consuming example.
   Record source, compiler, dependency and command receipts for both environments.
4. Check declaration axiom dependencies, semantic fidelity, destination lint
   rules, module registration and import closure. Audit any renamed or replaced
   theorem against the same ring-level statement.
5. Obtain independent review before promotion. Preserve license/authorship and
   submit only the bounded reviewed contribution through the destination’s flow.

Lean compilation, theorem migration and an external mathematical contribution
remain follow-up work; this PR publishes the plan and offline starter.

Source: [Peirce owner at the recorded revision](https://github.com/nickgou-nuke/info-geometry-lean/blob/e2aa23c786c63c8992e8936346ed5f7782e4e164/lean/InfoGeometry/OperatorAlgebra/PeirceSpine/Basic.lean).

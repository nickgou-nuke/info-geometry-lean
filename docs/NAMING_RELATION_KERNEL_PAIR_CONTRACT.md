# Naming relation and kernel-pair theorem contract

## Input and normalization

Source: the user-provided `PoincareAphorism` and `HenriPoincare` Lean
proposals. The words “poetry” and “mathematics” are formalized as collision
predicates on a relation or function. “Poincare duality” here means only the
definitional equivalence obtained by transposing a binary relation; it is not
topological Poincare duality.

## Exact carriers and definitions

- A naming relation has carrier `Names → Things → Prop`.
- A poetic relation collision consists of distinct `n₁ n₂ : Names` and a
  `t : Things` related to both names.
- A mathematical relation collision consists of distinct `t₁ t₂ : Things`
  related to a common name.
- A function `denote : Names → Things` has a poetic collision exactly when a
  fiber `{n : Names // denote n = t}` contains two distinct elements.
- A function `nameOf : Things → Names` has a mathematical collision exactly
  when it is not injective. A mathematical abstraction additionally assumes
  surjectivity.
- For finite `X` and `Y`, the strict cardinality result assumes both
  `Function.Surjective f` and `¬ Function.Injective f`.
- The kernel pair is the subtype
  `{p : A × A // f p.1 = f p.2}` in `Type`; the pullback result is for this
  explicit carrier and its two projections.

## Reused Mathlib results

`Mathlib.CategoryTheory.Types.Basic` supplies the equivalences between
epimorphisms/surjections and monomorphisms/injections in `Type`.
`Mathlib.Order.Setoid.Basic` supplies `Setoid.quotientKerEquivRange`, the
first-isomorphism theorem for functions. `Mathlib.Data.Fintype.EquivFin`
supplies `Fintype.card_lt_of_surjective_not_injective`. The generic sigma-fiber
equivalence is already Mathlib's `Equiv.sigmaFiberEquiv` and is not duplicated
in this owner.

## Owner and validation

Owner: `lean/InfoGeometry/Categorical/NamingRelationKernelPair.lean`.
The owner proves relation-transpose equivalences, the fiber characterization,
the surjective/noninjective `Type` characterization, finite cardinality
contraction, the injectivity criterion for the kernel quotient projection, and
the kernel-pair pullback and non-diagonal criterion. The generic quotient-to-
image equivalence is reused directly from Mathlib.

Validation command:

```bash
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/Categorical/NamingRelationKernelPair.lean
```

The local check passed on the current checkout. `#print axioms` reported only
Mathlib's permitted foundational axioms `propext`, `Classical.choice`, and
`Quot.sound` where used; the relation-transpose and fiber-equivalence theorems
reported no axioms.

## Claims not established

A nontrivial fiber does not imply a (locally) trivial fiber bundle. The sigma
equivalence is set-theoretic and carries no topology. No categorical
Poincare-duality theorem or identification of poetry with mathematical
abstraction beyond the stated collision definitions is claimed.

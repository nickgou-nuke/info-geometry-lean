# Formalization Discipline

> Status: repository guidance subordinate to `AGENTS.md`.
> Scope: Lean formalization, external-corpus bridges, and generated theorem targets.

Lean owners contain definitions of actual mathematical objects and theorems
whose proof terms establish their declared propositions. A missing construction
or proof stays in its task contract until it can be implemented and proved.

## Theorem ownership

- Reuse the canonical repo or Mathlib definition for the relevant carrier,
  operations, topology, algebraic structure, and maps.
- State the smallest mathematically meaningful theorem over those definitions.
- Prove the theorem in Lean from its actual mathematical premises and previously
  established results.
- Keep assumptions that belong to the mathematical statement explicit. Do not
  introduce assumptions, structure fields, certificates, or records that merely
  supply the desired conclusion.
- When the construction or proof is not available, keep its target and source
  provenance in the task contract. Do not create a Lean declaration pretending
  that the target has been discharged.
- Record the exact statement, carrier, operations, premises, dependencies, and
  validation result for every promoted theorem.

## Forbidden proof substitutes

- `sorry`, `admit`, custom axioms, `native_decide`, unsafe proof bypasses, and
  equivalent proof holes in promoted owners.
- A theorem that returns a proof stored verbatim in a field, certificate,
  witness, or assumed interface.
- A `True`-valued record, status tag, registry entry, or generated report used
  as proof of the proposition it describes.
- Renaming a hypothesis or assumed structure field and presenting it as a
  constructive derivation.
- Promoting a finite, scalar, diagonal, or commuting model as proof of a
  noncommutative, infinite-dimensional, or analytic claim without a proved map
  and compatibility theorem.
- Treating an external repository, CAS output, graph result, or generated
  artifact as local Lean proof authority.

## Legitimate structures and premises

Mathematical structures remain appropriate when their fields define the
mathematical objects under study: a group carries its operations and laws, a
topological space carries its open-set structure, and a category carries
composition and identities. Theorems about these structures must derive their
conclusions from those definitions and laws. A structure must not package the
conclusion of the theorem being claimed.

Theorem premises are appropriate when they state conditions that the theorem
actually needs, such as positivity, continuity, invertibility, or membership in
a subspace. Prove these conditions from the existing construction when they
follow from it; do not make a target conclusion a premise of its own proof.

## External context

External literature, CAS computations, retrieval records, and agent output may
guide theorem discovery. They do not prove a Lean proposition. State the
repo-owned theorem independently, provide its proof term, and audit its
transitive axiom dependencies. The permitted foundational axioms are
`propext`, `Classical.choice`, and `Quot.sound`.

## Review checklist

Before accepting a theorem owner:

1. Read the actual carrier, operations, theorem statement, proof, imports, and
   consumers.
2. Verify that every premise belongs to the mathematical statement and is not
   a repackaged target conclusion.
3. Check that the proof term derives the conclusion rather than projecting it
   from a record field or certificate.
4. Distinguish the theorem's proved scope from adjacent physical, analytic, or
   classification claims.
5. Run the exact locked Lean check, declaration axiom audit, and relevant
   semantic/source checks. Report their individual scopes.

For generated prose and speculative mathematics, use the theorem-contract
workflow in `docs/ALCHEMICAL_QMS_SOP.md`. Keep unfinished targets in the
contract, not in promoted Lean source. Repository acceptance requirements are
defined by `AGENTS.md`.

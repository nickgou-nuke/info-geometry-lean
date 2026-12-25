# Freed lecture notes: finite algebraic formalization

## Provenance

Daniel S. Freed, *Lectures on Twisted K-Theory and Orientifolds*, dated
June 15, 2012. User-supplied vienna.pdf, SHA-256
`3c385eb6d4940296b4a9206c47c472b3ed00346171b7fe4d2fa49d105b49be92`.
The notes describe lectures and supplementary exercises. The motifs below
are interpretive labels for mathematical patterns, with no claim about
unconscious psychological content.

## Motifs and scope

| Motif | Source | Exact formal surface | Status |
|---|---|---|---|
| Exchange and parity | (1.5) | Koszul sign on `ZMod 2`, symmetry, bilinearity in multiplicative form, square one | Proved |
| Double cover and obstruction | (1.10)–(1.13), (1.95) | Surjection `ZMod 4 →+* ZMod 2`, kernel and no additive section | Proved for groups |
| Composition defect | (1.10)–(1.11) | Explicit normalized carry 2-cocycle, non-coboundary and lift formula | Proved in the cochain model |
| Opposite squares | (1.14) | Real odd matrices with squares +1 and -1, anticommutation with grading and each other | Proved |
| Clifford realization | (1.6), (1.14) | Mathlib Clifford lifts of both quadratic lines and the repository's split quadratic form | Proved as representations |
| Sign transport | (1.95)–(1.99) | Sign character induced by a parity homomorphism, square trivial | Proved for group characters |
| Cancellation | (3.1), (3.68) | Tensor square of the explicit projective plane action is a genuine representation | Proved as a finite algebraic analogue |
| Classification and geometry | (1.28), (1.30), (1.82), (1.103), (1.152) | Morita classification, twisting spectra, Bott periodicity | Open in this development |
| Worldsheet anomaly | (3.1), (3.63)–(3.72) | Flat Pfaffian and B-field lines, index-theoretic trivialization | Open in this development |

## Dependency order

- `Parity` supplies the sign laws used by `SignHolonomy` and `ProjectivePlane`.
- `CentralExtension` supplies the section used by `CarryCocycle`.
- `CliffordLines` supplies the matrices used by `ProjectivePlane` and the
  split-form lift in `SplitCliffordBridge`.
- `DoubleLift` uses the projective product law and the sign-square law.
  Its identification of the sign with the carry uses `CarryCocycle`
  and `SignHolonomy`.
- `SplitCliffordBridge` imports the existing
  `InfoGeometry.Clifford.SplitQ11` owner. The quadratic form is reused
  directly. The representation is a homomorphism from its Mathlib
  Clifford algebra. No equivalence or faithfulness is asserted.

The analogy between the last tensor square and the analytic cancellation in
Theorem 3.1 is conceptual. The finite theorem supplies no index theorem,
geometric line bundle, spin structure, or topological trivialization.

## Verification

Targeted Lean 4.34.1 checks used Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The two existing owner
sources were separately compiled from the GitHub `src/` copies. The
new modules and the audit were then compiled in dependency order against
those compiled owners and the pinned Mathlib cache. The existing
`SplitQ11` source emitted a deprecated-import warning.

In an independent repository checkout, use the maintained build wrapper:

    python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.TwistedK.All
    python3 tools/infra/run_locked_lean.py src/InfoGeometry/TwistedK/Audit.lean

The audit prints axiom dependencies for 34 theorem declarations and four
representation definitions. The generated verification log records the
actual output. Full repository builds and repository-wide policy gates
have not been run.

# Topological symmetry in quantum field theory

Source: D. S. Freed, G. W. Moore and C. Teleman, *Topological Symmetry in
Quantum Field Theory*, arXiv:2209.07471v4, 31 July 2024. The supplied
77-page paper is the source for this extraction.

## Scope

This is a finite algebraic formalization of selected mechanisms. The paper's
field theories, bordisms, higher categories and quantization functors are
not constructed by these modules. All theorem statements below are checked
on their declared carriers.

| Source | Lean owner | Result |
|---|---|---|
| §1.2, group algebras | TopologicalSymmetryFusion | A rational group algebra of an involution has an averaging idempotent. For a nonidentity involution it is nonzero and nonunit. Its complement is an orthogonal idempotent. |
| §1.3, augmentation | TopologicalSymmetryFusion | The augmentation sends the average to one. |
| §1.4, splitting obstruction | TopologicalSymmetryExtension | Reduction Z/4 → Z/2 is surjective and has no additive section. The carry is a nontrivial 2-cocycle, with its representative arithmetic proved. This finite extension is an example of the obstruction mechanism. |
| §4.4.1, associator | TopologicalSymmetryAssociator | The trivial-action 3-cocycle equation is equivalent to the additive pentagon equation. The differential squares to zero in the relevant degree, and changing by a coboundary preserves the pentagon. |
| §4.4.1, nontrivial k-invariant mechanism | TopologicalSymmetryAssociator | The trilinear cubic on Z/2 is a 3-cocycle and is not the coboundary of any 2-cochain, including unnormalized ones. |

## Causal order of the proofs

1. Construct the group-algebra basis elements and use their multiplication.
2. Form the average and prove idempotence, nonvanishing and noninvertibility.
3. Compute the augmentation and complementary projector relations.
4. Independently, compute the carry of the Z/4 representatives and prove
   the cocycle law and obstruction to a section.
5. Define cochain differentials, prove the pentagon equivalence and d3 d2 = 0.
6. Prove the cubic cocycle identity and the mod-two non-coboundary result.

The last result is an explicit cochain obstruction. No identification with a
particular Mathlib group-cohomology quotient is claimed. In §4.4.1 the paper
uses the k-invariant in the monoidal structure of a quantized category.
The present scalar pentagon does not construct that category or its
quantization, nor establish a classification of 2-groups.

## Repository fit

The existing Canonical/ProjectiveMultiplierCocycle owner proves a scalar
multiplier identity from nonzero projective operator lifts. The new
extension and associator modules use additive finite coefficients and
address distinct obstruction statements. The fusion example uses Mathlib
MonoidAlgebra directly. It does not assert that every topological defect
is a group-algebra element.

## Verification

Target: Lean 4.34.1, Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
Run from the repository root after applying the patch.

    lake env bash scripts/verify_topological_symmetry.sh

The script compiles the three modules to a temporary directory, then audits
all 26 theorem declarations with print axioms. The recorded local run used
the matching Lean and Mathlib installation directly. The audit reports only
propext, Classical.choice and Quot.sound. No sorry or custom axioms are
introduced. The full repository build and remote CI were not run.

## Open work

A full formalization would require a monoidal category realizing the
associator, a proof connecting the cocycle to Mathlib group cohomology,
the twisted convolution construction of §4.4.1, and a model of the
bordism and finite homotopy quantization machinery of Appendix A.

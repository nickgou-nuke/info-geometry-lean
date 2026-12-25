# Projective lifts and descent

Source: Daniel S. Freed, *What Is an Anomaly?*, arXiv:2307.08147v1
(14 July 2023), §§1–5 and Appendix A. The supplied PDF has SHA-256
`0c1badb5b7795a33d9c32ba0fe14902f5c4e831acbf993f48b190a517d3a10aa`. The paper is the source of the mathematical themes below.
The archetype labels are organizational interpretations of the text.

## Extracted stream

| Pattern | Source | Mathematical content | Status here |
|---|---|---|---|
| Equivalence under scale | §1 | Linear lifts can differ by a central scalar. | Existing projective-lift owner |
| Composition and coherence | §1 | Associativity constrains the multiplier by a 2-cocycle equation. | Reuses the owner’s `multiplier_cocycle` |
| Choice and obstruction | §1 | A scalar rephasing can make the lift multiplicative exactly when the multiplier is a coboundary. | Proved for injective scalar map |
| Freedom of choice | §1 | Two trivializations differ by a character. | Proved for commutative phases |
| Probability versus amplitude | §2 | Transition probabilities are invariant under unit phases; amplitudes carry line data. | Context only |
| Locality and categorical degree | §3, Appendix A | Projective field theories require coherent line and gerbe data. | Open at field-theory level |
| Descent along a field map | §4 | An anomaly must descend to background fields before integration can take values in fixed lines. | Algebraic analogue proved under fibre constancy |
| Spinor anomaly | §5 | The proposed differential lift involves the spin Thom class, KO multiplication and Pfaff. | Paper’s conjectural formula; unformalized |

## Causal order of the proved statements

1. The existing `ProjectiveRepresentationCocycle.Data` supplies a lift,
   multiplier, central scalar map and multiplication law. Its
   `multiplier_cocycle` derives the cocycle law from associativity and
   injectivity.
2. `rephaseLift_mul` uses centrality to move scalar factors through lifts.
   `rephaseLift_mul_iff` also uses injectivity to cancel the scalar map.
3. `homOfRephase` and `exists_strict_rephase_iff` use that equivalence.
   `ratioCharacter` compares two solutions in a commutative phase group.
4. `no_trivialization_of_asymmetric` rules out a trivialization when the
   multiplier is asymmetric on commuting group elements. The finite
   example supplies an explicit normalized cocycle and proves this obstruction.
5. For a surjective group homomorphism, `descendedFactor` uses a choice of
   preimages. Fibre constancy gives its pullback law, uniqueness and
   preservation of the cocycle law. `descendedLift_cocycle` obtains the
   latter law from the existing projective owner.
6. `descended_trivialization_pullback` and `trivialization_descends`
   transport trivializations. The reverse direction requires the chosen
   trivializing cochain to be constant on fibres.

The owner convention is
`lift (g*h) = scalar (multiplier g h) * (lift g * lift h)`.
Consequently the trivializing equation is
`f (g*h) * multiplier g h = f g * f h`.
The finite example uses multiplicative notation for the additive group of
`ZMod 2` and its bilinear pairing on the Klein four group.

## Scope and limits

The descent result is algebraic. A homomorphism of groups is not a map of
field sheaves or bordism categories. Fibre constancy is an explicit
hypothesis, and a trivialization upstairs need not be fibre-constant.
No Wigner theorem, analytic quantization, differential gerbe, bordism
functor or spinor anomaly formula is established here. The paper describes
the differential lift in §5 as conjectural. Descent of a classical anomaly
also does not determine every possible quantum contribution (§4).

## Repository basis

The owner files match commit
`73513a3e99bd421f234506da4eb17d75121ac39b` in
`nickgou-nuke/info-geometry-lean`. The additions target the `lean/` source
lane. The separate `src/` lane and umbrella imports are unchanged.

## Files and validation

- `lean/InfoGeometry/Canonical/FreedProjectiveDescent.lean`
- `lean/InfoGeometry/Canonical/FreedProjectiveExample.lean`
- `tests/FreedProjectiveAudit.lean`

In a full repository checkout, use the pinned toolchain and the repository
build lock:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.Canonical.FreedProjectiveExample
python3 tools/infra/run_locked_lean.py tests/FreedProjectiveAudit.lean
```

Local validation used Lean 4.34.1 and Mathlib revision
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The new source files and audit
compiled successfully. The upstream projective owner was fetched from the
repository and compiled in an isolated verification directory with its
umbrella `import Mathlib` narrowed to `import Mathlib.Tactic` because the
umbrella object was unavailable locally. Its declarations and proofs were
unchanged. Its finite-spin dependency was compiled from repository source.
The full Lake build and repository gates were not run. The included axiom
output records only `propext`, `Classical.choice` and `Quot.sound`.

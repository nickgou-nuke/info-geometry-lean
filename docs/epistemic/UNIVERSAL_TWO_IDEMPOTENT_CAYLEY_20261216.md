# Epistemic compilation: universal two-idempotent / Cayley core

**Status (2026-12-16):** candidate for upstream **draft** review. Source generated from
`Pasted text(20261216-131038).txt` and matched against the accessible
`nickgou-nuke/info-geometry-lean` default branch at
`73513a3e99bd421f234506da4eb17d75121ac39b`.
**Native Lean compilation, kernel axiom audit, and repository-wide build have not
been performed in this execution environment.** A custom polynomial rewrite
checker independently confirmed the six central ring identities, including the
inverse-free Cayley intertwining law, under idempotence; this is not a Lean certificate.

## Frozen intake, signs, and owner choice

Carrier: arbitrary associative unital ring `A`; idempotents `p q : A`.
No involution, spectral measure, positivity, division by two, topology, or
normalized density matrix is assumed.

Use `D=p-q`, `B=p+q-1`, `S=2p-1`, `T=2q-1`, `K=T*S`.

* `D*B + B*D = 0`;
* `D^2+B^2=1`;
* `[p,q]=D*B`;
* `B^2` and `D^2` commute with each of `p`, `q` (not with arbitrary elements of `A`);
* `(1+K)*D=(1-K)*B`;
* if `B*bInv=1`, then `(1+K)*(D*bInv)=1-K`;
* if also `kInv*(1+K)=1`, then `D*bInv=kInv*(1-K)`.

The direction of the Cayley fraction is fixed by `K=T*S`. The alternate
relative coordinate `1-p-q` equals `-B` and changes signs in the inverse
formula. One must not replace `D*B⁻¹` by `B⁻¹*D` without a minus sign.

Existing owners inspected:

* `Core/PeirceDecomposition.lean` — native associative Peirce corners;
* `Core/PeirceQuadraticFrame.lean` — independent opposite-corner quadratic laws;
* `Core/PeirceAdjointCycle.lean` — ordinary idempotent adjoint cubic;
* `Singular/ProjectionDifferenceTripotence.lean` — projection-difference
  cubic criteria and honest noncommuting counterexamples;
* `AGENTS.md` and `skills/epistemic-compilation/SKILL.md` — acceptance policy.

The new owner proves *relative* polynomial identities without duplicating
the earlier single-projection or tripotence theorems.

## Claim classification

| Claim | Status |
| --- | --- |
| 16 inverse-free two-idempotent ring lemmas | source candidate, awaiting Lean elaboration |
| 2 lemmas on explicitly supplied inverse certificates | source candidate, awaiting Lean elaboration |
| The pair generates a rank-at-most-four algebra over a central coefficient ring | open: requires a precise generated subalgebra and spanning theorem |
| `B` as a bounded modular coordinate of a standard real subspace | conditional on standard-subspace geometry; no such construction here |
| `Delta=(1-B)/(1+B)` and `H=2 artanh B` | conditional: positive spectral chart and functional calculus needed |
| `P*B⁻¹=P*(B²)⁻¹*Q` | algebraic chart target; NOT claimed by this PR |
| Krein strict angular contraction and maximal definiteness | analytic/topological extension, not proved here |
| Hessian / Fisher / modular-state interpretation | conditional; not inferred from scalar logit formulas |
| Relative Fredholm index and singular sector pairing | conditional on Fredholm and finite-dimensional kernels |
| Green functions, resolvents, vacuum overlap, reflectionless de Sitter | analytic/scattering targets; not implied by ring identities |

## Acceptance instructions

Run from an independent non-symlinked repository checkout on its pinned
Lean 4.34.1 / Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612:

```bash
git rev-parse HEAD
git status --short
python3 tools/infra/run_locked_lean.py   lean/InfoGeometry/Core/UniversalTwoIdempotentClifford.lean
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock   InfoGeometry.Core.UniversalTwoIdempotentClifford
```

Then perform the repository's staged proof gate and live declaration axiom
audit; inspect *all* generated/private constants; permitted transitive axioms
are `propext`, `Classical.choice`, and `Quot.sound` only. Do not mark the draft
ready for review until this acceptance has produced receipts tied to the exact
commit and owner hashes.

## Next bridge (unimplemented)

1. Prove a two-sided inverse chart for `B`, and prove the oblique projection
   identity by reusing `MixedProjector`/certified-inverse owners once the
   reconstructed source is actually present on the chosen branch.
2. Construct a standard real subspace, distinguish its real orthogonal
   projections from arbitrary ring idempotents, and prove a reference-backed
   Rieffel–van Daele/Longo modular operator identity with all domains.
3. Prove the finite trace-logit Hessian first; for the noncommutative Hessian,
   use Fréchet derivatives of operator logarithms, not scalar second derivatives.

**Do not claim:** a Clifford-algebra isomorphism, a Tomita modular operator,
an analytic Feynman propagator, or an all-repository compilation from this draft.

# Homogeneous Peirce–Morrison–Kato/Cayley: theorem contract

**Status: compiler-unverified draft.** This is an epistemic-compilation candidate for the attachment `Pasted text(20261216-131030).txt` (2026-12-16), not a claim that the full twelve-module roadmap has been formalized. The repository base is `main@73513a3e99bd421f234506da4eb17d75121ac39b`; no toolchain or Mathlib pins have been changed.

## Carrier and exact claims

- **Homogeneous algebra:** `[Ring A]`, `E*E=λ*E`, `E*λ=λ*E`. The unnormalized complement `λ-E` satisfies orthogonality and the quasi-idempotent law. The squared grading is `(2E-λ)²=λ²`. The case `λ=0` is retained.
- **Adjoint cubic:** `ad_E³(X)=λ² ad_E(X)` additionally assumes `X*λ=λ*X`. An arbitrary tripotent without the homogeneous relation is not sufficient.
- **Two idempotents:** `a=P-Q`, `b=1-P-Q`. Then `ab+ba=0`, `a²+b²=1`, `ba=[P,Q]`. The denominator is `Υ=b²=1-a²`; it is not automatically invertible.
- **Cayley:** With `K=(2Q-1)(2P-1)`, `b(1-K)=a(1+K)`. Only if **both** `b` and `1+K` are represented by native `Units` does the draft conclude `b⁻¹a=(1-K)(1+K)⁻¹`. It also proves `b⁻¹a=b⁻²[P,Q]` and `(b⁻¹a)²=1-b⁻²=1-Υ⁻¹`.
- **Morrison rank one:** Over a commutative coefficient ring and a module, `R(v)=h(v)u` satisfies `R²=h(u)R`; for any linear `G:V*→V`, the unnormalized `M_h(k)=h(Gh)Gk - (Gh⊗h)Gk` satisfies `h(M_h(k))=0`. Symmetry and positive semidefiniteness of `G` are not hypotheses of this conservation identity and are not claimed as conclusions.

## Source ownership and provenance

Review against existing owners, rather than duplicating their public APIs:

- `lean/InfoGeometry/Clifford/Cl11ProjectiveMobiusBridge.lean` (concrete 2x2 real Clifford).
- `lean/InfoGeometry/Canonical/GrassmannianBundleCyclotomicOrientability.lean` (Peirce corners and idempotent adjoint cubic).
- `lean/InfoGeometry/Physics/TripotentAdjointCubicCounterexample.lean` (counterexample to a naively generalized cubic).
- `lean/InfoGeometry/Canonical/MorrisonCuntzGNSBridge.lean` and `lean/InfoGeometry/OperatorAlgebra/NontracialMorrisonGNSDecomposition.lean` (different Morrison/GNS contracts).
- `lean/InfoGeometry/OperatorAlgebra/PeircePotapovGinzburgCayley.lean` in still-unmerged draft PR #533, so this standalone candidate deliberately does **not** import it.

Primary curved-spacetime reference: Dereziński–Gaß, *Propagators in Curved Spacetimes from Operator Theory*, Ann. Henri Poincaré 27 (2026), 4645–4723, DOI 10.1007/s00023-025-01647-y, Appendix A.2–A.3.

## Necessary corrections to the raw intake

1. The symbol `D` in `𝓒²=1-D⁻¹` must denote `Υ`, not the relative difference `P-Q`. In this candidate it is `𝓒²=1-b⁻²`.
2. Noncommutative order matters: for `b=1-P-Q`, `ba=[P,Q]`, whereas `ab=-[P,Q]`.
3. The displayed Darboux factorization in the roadmap gives `A_n H_n = H_(n-1) A_n`, **not** its reverse; differential-operator domains remain outside this candidate.
4. Neither positive Krein spectra nor inverse symmetry alone identifies `K` with a Tomita modular operator.
5. Nothing is divided by `h(Gh)`, and no normalized density matrices are introduced.

## Acceptance and outstanding tasks

The source has a textual no-holes scan and a noncommuting finite-matrix numerical/polynomial sanity check, but **no Lean kernel build, no executed axiom audit, no semantic acceptance gate, and no pre-push gate**. The execution environment has neither `lean`/`lake` nor the pinned package cache, and outgoing GitHub DNS is unavailable. The GitHub connector can transfer files but cannot run the repository's serialized compiler wrappers.

Required commands in an independent checkout of this draft branch, under the shared lock:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.OperatorAlgebra.HomogeneousPeirceMorrisonCayleyAudit
python3 tools/infra/run_locked_lean.py lean/InfoGeometry/OperatorAlgebra/HomogeneousPeirceMorrisonCayley.lean
```

Then run the strict staged gate, semantic-content audit, and exact-commit pre-push hook; inspect the 17 declaration axiom outputs and fix any compilation failures without `sorry`, custom axioms, `unsafe`, or vacuous wrappers. This **draft must not be merged as verified code before those checks pass**.

The multi-constraint positive Schur complement, bounded Krein graph complementarity, logarithmic/functional-calculus bridge, real phase, Cartan curvature, Darboux factorization and reflectionless Feynman application remain subsequent separate theorem contracts.

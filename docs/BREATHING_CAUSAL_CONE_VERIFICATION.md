# Breathing causal cone: verification record

## Current disposition

**Draft publication; source reviewed; kernel acceptance pending.**

Base: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
Toolchain pin: `leanprover/lean4:v4.34.1`.
Mathlib pin: `d13f23b723b8a846827a245b89c10fc7d3f11612`.

The user requested upstream publication after the preceding discussion had
explicitly distinguished mathematical deductions from new Lean compilation.
This publication preserves that distinction. A draft PR is a review artifact;
it is not a claim that the root package or its publication gate has passed.

The shared build lock was observed actively held by a preexisting
`grh-compatibility` process, acquired on 2026-12-06 at 12:49:43 UTC. The pinned
Mathlib cache hydration and focused Lean checks were queued behind that lock.
The existing build was not terminated and the lock was not reset or bypassed.

## Source review

The non-authoring reviewer `/root/owner_scope` inspected the four new
mathematical owners, the two reused owners, the declaration audit, and the
contract. Mathematical source semantics passed. This is separate from Lean
elaboration and kernel checking.

Two documentation corrections were applied after review:

1. The proposed BKM radial/shape splitting now states positivity, trace-one,
   self-adjointness, and trace-zero tangent hypotheses.
2. The quantization counterexample is called explicit rather than already
   checked while kernel acceptance is pending.

The review confirmed that arbitrary finite rectangular real matrices are
retained, that the normalized decoder is constructive from labeled blocks,
that the dyadic order compares actual equivalence relations, and that the
dependency quotient identifies exactly mutually reachable keys. The strict
rank condition is an explicit sufficient condition for no quotient collapse.

## Executed checks

| Check | Result | Scope |
|---|---|---|
| `python3 -m unittest tests.test_operator_geometry_audit_scope -v` | PASS, 10 tests | Existing regression tests for exact audit scope and rejection of missing, unsafe, partial, axiomatic, or inconsistent records |
| `placeholder_audit.py ... --strict` | PASS, zero hard findings; six soft findings | Four new mathematical owners |
| `semantic_vacuity_gate.py ... --fail-on error` | PASS, zero errors; sixteen lexical warnings | Four new mathematical owners |
| `proof_proxy_staged_gate.py` | PASS | Staged publication files and their inspected import surface |
| `git diff --cached --check` | PASS | Staged patch whitespace |

The heuristic warnings were independently reviewed. They concern definitional
block readouts, evaluation at zero, branch selection, matrix cancellation,
floor-theorem reuse, and trace normalization. These are valid short API lemmas
used by substantive theorems. They do not assume the decoder, positive
definiteness, refinement, or fixed-space conclusions.

## Required focused kernel check

The selected source closure consists of exactly these six repository modules:

1. `InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow` (reused).
2. `InfoGeometry.Canonical.RealBreathingCone` (new).
3. `InfoGeometry.Analysis.DyadicRefinement` (new).
4. `InfoGeometry.Canonical.DirectedBlockEncoding` (new).
5. `InfoGeometry.Canonical.OperatorContentNetwork.DependencyPoset` (reused).
6. `InfoGeometry.Canonical.OperatorContentNetwork.DependencyArchetypePoset` (new).

The closure currently imports 23 native Mathlib roots. The dedicated workflow
derives these roots from the current source, obtains their pinned cache, and
executes:

```bash
python3 tools/quality/check_operator_geometry.py \
  --repo . --mathlib /path/to/pinned-mathlib --work-dir /path/to/verification \
  --owner InfoGeometry.Canonical.LoxodromicHorizonThreeProjectorFlow \
  --owner InfoGeometry.Canonical.RealBreathingCone \
  --owner InfoGeometry.Analysis.DyadicRefinement \
  --owner InfoGeometry.Canonical.DirectedBlockEncoding \
  --owner InfoGeometry.Canonical.OperatorContentNetwork.DependencyPoset \
  --owner InfoGeometry.Canonical.OperatorContentNetwork.DependencyArchetypePoset \
  --owner-warnings-as-errors --audit \
  --audit-source tools/quality/BreathingConeDeclarationAudit.lean
python3 tools/quality/operator_geometry_dependency_order.py \
  /path/to/verification/declaration-audit.jsonl \
  /path/to/verification/dependency-order.json
```

The audit enumerates all declarations owned by those modules, collects
transitive axioms, rejects unsafe/partial/local-axiom declarations, and checks
against `propext`, `Classical.choice`, and `Quot.sound`. The graph extractor
uses the recorded constant dependencies from the checked types and values.
No graph has been called fresh or checked before this execution succeeds.

The checker repair restores one missing closing line in the existing
baseline-source lookup. It preserves source-blob comparison and all audit
rejection conditions. No dependency or toolchain pin is changed.

## Not yet certified

- The six-module Lean compilation and axiom-audit execution.
- A fresh compiled declaration-dependency graph.
- The root Lake workspace, all default targets, and pre-push quality gate.
- Any missing analytic BKM, conformal-diamond, causal, entropy, RG, or physical
  interpretation bridge listed in the contract.

The new scoped CI workflow is a reproducible check, not a substitute for the
repository's broader integration gate. Its actual run result must be inspected
before changing the kernel-acceptance status above.

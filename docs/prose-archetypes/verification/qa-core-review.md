# Independent QA of the non-metric Majorana archetype owners

Date: 2026-12-14

## Decision and scope

**PASS for the four non-metric owners listed below.** Independent source review found no blocking mathematical or implementation issue. One fresh serialized source-closure compilation and native transitive axiom audit completed successfully. No repository sources were edited during this review.

The reviewed checkout is `/workspace/scratch/bff785b7f243/info-geometry-lean`, based on commit `73513a3e99bd421f234506da4eb17d75121ac39b`. Acceptance attaches to the exact working-tree source hashes recorded below, not merely to that base commit or to the staged index.

The accepted owners are:

- `InfoGeometry.Algebra.CliffordBivectorAction`
- `InfoGeometry.Algebra.MajoranaSignatureObstruction`
- `InfoGeometry.Modular.KMSOrientationCounterexample`
- `InfoGeometry.Epistemology.MajoranaProseArchetypes`

`InfoGeometry.Geometry.BlochBallMetricComparison` was necessarily compiled as a dependency of the registry. I authored that metric candidate, so **this report does not give independent semantic acceptance to the metric owner**. Its independent review belongs to another reviewer. Registry review here checks the exact statement and evidence wiring of its metric entry without substituting for that owner review.

## Semantic review

### CliffordBivectorAction

The carrier is native `CliffordAlgebra Q`, with its generally noncommutative associative multiplication. The locally selected Lie bracket is the associative commutator. `product_commutator_vector` is proved over an arbitrary commutative ring and module from native `CliffordAlgebra.ι_mul_ι_add_swap`; it does not assume orthogonality or nondegeneracy.

Over the real numbers, the normalization is explicitly `bivector Q u v = (1/4) • [ι u, ι v]`. Its action has coefficients `(1/2) * polar Q`, which agree with the associated symmetric bilinear form. The four-term bracket formula has the signs forced by that action. The skewness identity is a genuine identity for the polar form.

`bivectorSpan` is independently defined as a native linear span. Bracket closure is then established from the generator formula using native two-argument span induction, before packaging the result as `LieSubalgebra`. Closure is not assumed in a structure field.

`orthonormal_phase_not_commute` uses `Q u = Q v = 1` and `polar Q u v = 0` to obtain the nonzero commutator `-2 • ι Q v`. Nonzeroness comes from the native Clifford square relation and nontriviality supplied by the contraction import. This is a valid conditional noncentrality witness and does not introduce an external scalar imaginary unit.

Limits: the file does not identify this Lie subalgebra with an orthogonal Lie algebra, construct a spin group or its smooth action, introduce supercharges, or derive physical spacetime. The header accurately states these limits.

### MajoranaSignatureObstruction

The carrier is an ordinary positive real inner product space, and the operator is a native real `LinearMap` on the whole space. Symmetry and `A (A x) = -x` imply

`-⟪x,x⟫ = ⟪A x,A x⟫`.

Both squared norms are nonnegative, so `x = 0`. The nontrivial-space corollary therefore excludes `A * A = -1` for a symmetric endomorphism. The phase corollary is the exact contrapositive.

The result is not vacuous: symmetry itself is not contradictory, and the contradiction arises from its conjunction with the negative square on a nonzero positive inner product space. It makes no claim about indefinite pairings, a Krein adjoint, skew-adjoint generators, or operators defined only on a proper domain. Those are explicitly separated in the header.

### KMSOrientationCounterexample

The carrier is the full real `2 × 2` matrix algebra. The density is `diag(1/3, 2/3)`, its positive definiteness and trace one are proved, and `diag(3, 3/2)` is certified as its inverse on both sides. The probes are the off-diagonal matrix units `E₀₁` and `E₁₀`, correctly described as non-self-adjoint operator probes. Their noncommutation is proved explicitly.

`correct_boundary` reuses the existing owner `InfoGeometry.NCG.KMS.kms_condition` for arbitrary matrices `X` and `Y`, with both inverse hypotheses discharged. It preserves the exact convention `Δ(Y) = ρ * Y * ρ_inv`.

The reversed twist evaluates to `1/6`, while the ordered boundary value is `2/3`. Thus `reversed_boundary_fails` is an actual noncommutative witness to an orientation error, not a scalar or commuting replacement of the operator problem. The diagonal choice of the fixed density does not diagonalize the probes or their multiplication.

Limits: this proves a finite algebraic boundary comparison. It does not construct analytic continuation on a strip, prove the analytic KMS theorem, or develop Tomita–Takesaki theory. The header accurately distinguishes these claims.

### MajoranaProseArchetypes

The module reuses the existing `InfoGeometry.MetaCompiler.TypedArchetype` and registry. The existing type's `.proved` index requires `evidence : ∀ x, claim x`; the new entries supply the corresponding owner theorems directly. They do not use placeholder evidence or an arbitrary truth field.

The five registered entries preserve the actual carriers and hypotheses: vector triples in native Clifford algebra, arbitrary members of the bivector span, real inner-product metric arguments with the open-ball condition, symmetric real endomorphisms on a nontrivial space, and arbitrary full matrix operator probes for the fixed positive density.

The header accurately identifies this as a manually populated semantic index. The `phase` field is explicitly a presentation label; it does not assert that a phase number proves a causal implication. This module does not implement a natural-language parser, recover psychological hidden content, or certify every physical interpretation in the intake. The imported metric entry is correctly wired to the stated owner theorem; independent acceptance of that owner is excluded from this report as explained above.

## Fresh serialized verification

Exactly one checker invocation was run, without `--incremental` and without `--skip-audit`:

```bash
python3 tools/quality/check_clifford_dirac.py --mathlib-root /workspace/scratch/7d6d5ebabccf/native-validation/mathlib --lean /workspace/scratch/7d6d5ebabccf/native-validation/lean_serial.py --output /workspace/scratch/bff785b7f243/verification/qa-core --target InfoGeometry.Algebra.CliffordBivectorAction --target InfoGeometry.Algebra.MajoranaSignatureObstruction --target InfoGeometry.Modular.KMSOrientationCounterexample --target InfoGeometry.Epistemology.MajoranaProseArchetypes
```

Working directory: `/workspace/scratch/bff785b7f243/info-geometry-lean`.

The checker used `tools.build_lock.BuildLock` on `/tmp/info-geometry-build.lock`, waited in the shared queue, and retained its lock descriptor across its compiler subprocesses. No isolated or unlocked compiler was launched. The pinned wrapper runs Lean with one worker and synchronous elaboration; it does not bypass kernel checking.

Observed result:

- Process exit code: `0`; final marker: `PASSED`; report status: `passed`.
- Eight repository modules in the exact dependency closure compiled from copied current sources.
- Every closure module returned `0` with **zero warnings**.
- Reused outputs: **zero**.
- Native target-owner declaration audit: **59 declarations**, including generated declarations.
- Allowed axioms observed: **`propext`, `Classical.choice`, `Quot.sound` only**.
- The audit rejects unsafe or partial selected declarations and checks each selected declaration's transitive axiom dependencies using native `Lean.collectAxioms`.
- A separate textual scan of the four reviewed files found no `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `partial` occurrences. This scan is supporting evidence, separate from compilation and the native audit.

The exact compiled closure was the four target modules plus `InfoGeometry.Algebra.FiniteSpinAlgebra`, `InfoGeometry.NCG.NoncommutativeKMSModularState`, `InfoGeometry.Meta.ArchetypePipeline`, and `InfoGeometry.Geometry.BlochBallMetricComparison`.

Toolchain: `leanprover/lean4:v4.34.1`.

Actual Lean: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`.

Pinned Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`. The checker verified the Mathlib revision and tracked-source cleanliness before and after compilation.

## Source identity and artifact integrity

After the checker finished, an independent Python SHA-256 readback compared every live closure source and copied source to the report; every recorded compiled artifact to its recorded hash; all evidence-manifest entries to their corresponding files; and every checker-helper hash to the current helper source. All comparisons matched: **8 live/copy source pairs, 8 compiled artifacts, 15 evidence-manifest entries, and all 4 checker helpers**. No integrity failures were observed.

| Accepted owner | Audited declarations | SHA-256 of exact source |
|---|---:|---|
| `InfoGeometry.Algebra.CliffordBivectorAction` | 17 | `94cd47c8835eaf50a1a248b222a58e27b29378ae98e210b75adec2a37f142b3c` |
| `InfoGeometry.Algebra.MajoranaSignatureObstruction` | 3 | `740164df93b011bf7922eb6f83ab5c6610a563e91420365da9e9049c92c01497` |
| `InfoGeometry.Modular.KMSOrientationCounterexample` | 20 | `6b914ad16f4480bcae055a47b65b67268d4c9d28becf70b8097c85c7aeadbeac` |
| `InfoGeometry.Epistemology.MajoranaProseArchetypes` | 19 | `04dfd8cfacf83978be4fa2eab270c37bbdb0ba03ee8e392459dc1430eb32e8ea` |

Evidence files:

- `/workspace/scratch/bff785b7f243/verification/qa-core/report.json`, SHA-256 `e811bae155bdad33682b4de8ff894901ec5c497872c6fd8fa004e780ae9f9bd7`.
- `/workspace/scratch/bff785b7f243/verification/qa-core/axioms.log`.
- `/workspace/scratch/bff785b7f243/verification/qa-core/evidence-sha256.json`, SHA-256 `c9cf160e0b06eb35b988c0dd9509db00cd887eb34ccf378fec32eac0b84569c1`.
- `/workspace/scratch/bff785b7f243/verification/qa-core/src/CliffordDiracAudit.lean`.
- Compiler wrapper `/workspace/scratch/7d6d5ebabccf/native-validation/lean_serial.py`, independently read and hashed as `cd6052e1f85e1a6085b5b9c2ab0c5400def816ba3c8fefca27ad55f1964b214e`.

## Lock completion and remaining scope

The checker completed and released its shared build lock before this report was written. A subsequent lock-metadata read showed that another queued task, `compact-cartan-standard-lake`, had acquired it. This report does not claim that the shared queue is empty or that the compiler is globally idle; subsequent compiler work must continue through the shared queue.

No blocking defects remain in the four accepted owners at the recorded hashes. This is a scoped owner and dependency-closure certificate, not a whole-repository build, a proof of the complete prose, an independent metric-owner acceptance, or validation of future edits.

# Independent verification and acceptance

## Disposition — 2026-12-07

**ACCEPTED_WITH_LIMITED_SCOPE / `[accepted_limited_scope]`.** The three
canonical owner files and the final audit companion passed independent Lean
elaboration in the focused package with the repository's unchanged toolchain
and selected Mathlib pins. The focused result is `[kernel_verified]` at the
declared algebraic types. Root-package integration is **not accepted**: its
maintained build and OpenGauss Gate 4 kernel verification are blocked by the
missing `external_refs/Stacks` package directory.

This record was produced by `chiral_stress_qa`, distinct from the source
authors and the independent mathematical reviewer `physics_reference_check`.
QA read the final sources and review closures, reran the decisive checks, and
did not author or edit any theorem or definition. No acceptance claim relies
only on the author's reported build results.

## Execution fingerprint

- Git HEAD: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Branch: `codex/chiral-stress-transport-20261207`.
- Checkout: `/workspace/scratch/02ef46b52a97/info-geometry-lean`.
- Working-tree scope at verification: staged task-owned additions; all four
  final Lean source files byte-identical to their staged index versions. No
  unrelated modified files appeared in `git status --short`.
- Toolchain: `leanprover/lean4:v4.34.1`.
- Lean: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)`.
- Lake: `Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.

Compiler commands used the executable directory
`/workspace/scratch/02ef46b52a97/toolchain/lean-4.34.1-linux/bin` prepended to
`PATH`. All commands ran from the checkout above. Builds and source checks
were sequential and used the shared-lock wrappers. No active parent compiler
was present when QA began. No cache was deleted and no dependency pin was
changed.

The focused configuration compiles the actual `../../lean` sources, selects
the same nine Git dependency revisions from the root manifest, and has
separate build outputs. Its configuration guard ran on every invocation.
This focused package is not represented as a replacement for the root build
or publication gates.

## Final source checksums

Hashes identify the checked source snapshots; they are not themselves proofs.

| Artifact | SHA-256 |
|---|---|
| `lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean` | `ea7bc9a82b4b388f6b82f0b190c6f51dcf4f249f8cea9e6306b0c11784224db5` |
| `lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean` | `1a98d18fcacb290114661855bc8835815ffb7d0f6c94225a8b93ff4e1643b18a` |
| `lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean` | `37f79c15ef3cf354f81b32e5d209558cc54d1801b3cc47216692b4bfac79e531` |
| `verification/chiral-stress/Audit.lean` | `5ceb451b806c4433a9b3edbbc37bac8c28c20a90da86bd4fc6749c8bdf821652` |
| `verification/chiral-stress/THEOREM_CONTRACT.md` | `da1dfd31093de28dda44108add8288298d388c777d4ed5fc8483dafdad80d293` |
| `verification/chiral-stress/MATHEMATICAL_REVIEW.md` | `a6e0f2737a32cc96f772666c151a0683c8e7a4bd5b5b99660b489a3a53d3e61f` |
| `verification/chiral-stress/check.py` | `bbb78e5201faf30039d421498e03a8fd727bc8cb638b388b9a3b981b49e6476c` |
| `verification/chiral-stress/lakefile.toml` | `95dbbab14850d25841f3aad2431a6fdb6bb36455641ff5008cd6861698e1b856` |
| `verification/chiral-stress/lake-manifest.json` | `73a1303527b6903650124a7a56a375e825e11da39d96ff9d356114472e0aee9b` |
| `verification/chiral-stress/lean-toolchain` | `d5edba4e4b8faad9c1baeadb265716d20d03be4d1a2647dc5e35b0c0325bea7b` |

The source and audit hashes match the final A-A review closures. QA checked
the source hashes again after the compiler and gate runs. The README's later
addition of observed verification results is a coordinator reporting step,
not an additional theorem artifact covered by this checksum table.

## Compiler and axiom checks

Each command below was independently executed and exited **0**:

```bash
python3 verification/chiral-stress/check.py
python3 verification/chiral-stress/check.py --lean lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean
python3 verification/chiral-stress/check.py --lean lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean
python3 verification/chiral-stress/check.py --lean lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean
python3 verification/chiral-stress/check.py --lean verification/chiral-stress/Audit.lean
```

The first command completed successfully with 9032 jobs in its cached target
graph. The next three commands freshly elaborated each owner source rather
than relying only on the cached build result. Their direct-check logs contain
no Lean warnings. The final audit command also has no warnings. Existing
dependency warnings were replayed by the cached Lake build; that build is not
claimed to be warning-free.

The audit enumerates all **39 public owner declarations**: 10 definitions and
29 theorems. It also checks the two concrete real-matrix audit theorems,
`realMatrix_potential_weight_noncommute` and
`realMatrix_weighted_curvature_trace_eight`. The private fundamental
commutator helper is transitively covered by the public theorem dependencies.
QA compared the public source declaration names against the printed audit
names: no public declaration was omitted.

The final output contains **41 distinct axiom reports**:

| Reported axiom set | Declaration count |
|---|---:|
| None | 1 |
| `propext` | 2 |
| `propext`, `Quot.sound` | 13 |
| `propext`, `Classical.choice`, `Quot.sound` | 25 |

The axiom-free declaration is `jordanProduct`. The two declarations using only
`propext` are `frameTransportAddHom` and its application lemma. The remaining
reported dependencies are the permitted Lean/Mathlib foundations used
transitively by the linear-map, finite-sum, matrix, and proof infrastructure:
propositional extensionality, the quotient soundness principle, and classical
choice. They are not new assumptions asserting the requested physical or
algebraic conclusions. The explicitly quantified algebraic hypotheses in the
theorem statements remain hypotheses. No custom axiom or `sorryAx` occurs in
any of the 41 printed dependency sets.

## Static and semantic gates

The following exact commands each exited **0** on the final four Lean files:

```bash
python3 tools/infra/opengauss_screener.py lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean verification/chiral-stress/Audit.lean --strict --json
python3 tools/infra/opengauss_cli.py refute lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean verification/chiral-stress/Audit.lean --strict --json
python3 tools/quality/semantic_vacuity_gate.py lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean verification/chiral-stress/Audit.lean --fail-on error --json-out /workspace/scratch/02ef46b52a97/qa-semantic.json
git diff --check
git diff --cached --check
```

The strict screener and strict refuter reported zero traps, errors, or
warnings. A separate comment/string-stripped scan of the four final files
found no `sorry`, `admit`, authored `axiom`, `unsafe`, `native_decide`, or
`Prop := True` payload. The gate's staged-source preflight also passed.

The semantic-vacuity gate covered all four selected files and reported **zero
errors and five warnings**, all under its `trivial_surface` heuristic:

| Declaration | QA classification |
|---|---|
| `quadraticStress_symmetric` | The declared symmetry follows directly from the symmetrized product and symmetric Kronecker condition. It is not presented as the stress-balance theorem. |
| `potentialConnection_covariantDerivative` | Explicit API expansion of the optional `Γ=dμ` connection; it is not the independent curvature calculation. |
| `covariantEndomorphism_apply` | Definitional application lemma for a native linear endomorphism. |
| `frameTransportAddHom_apply` | Definitional application lemma for an additive homomorphism used in finite sums. |
| `clockPotential_apply` | Definitional application lemma for the native `smulRight` construction. |

These warnings are retained and classified, not suppressed or reported as a
clean semantic scan. They identify useful elementary API facts, not hypotheses
that assume the main conclusions or tautological replacements for them.

### Correction required during independent QA

The initial audit companion passed Lean but triggered the strict screener's
T16 requirement for an explicit noncommuting pair. The trace-eight theorem
was not recognized as that required witness. An added let-bound
noncommutation theorem also passed Lean, but the screener could not recover
the matrix carrier from result-level let-bindings. The author then used the
checker-supported native existential statement and supplied the same explicit
real `2×2` matrices in its proof. A-A reviewed the revised exact source, and QA
reran the strict screener and Lean audit successfully. No gate was edited,
waived, or bypassed. The owner hashes did not change during this audit-only
correction, so their already completed direct checks remain applicable.

## Root integration remains blocked

The following maintained root command was independently executed and exited
**1**:

```bash
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock InfoGeometry.OperatorAlgebra.NoncommutativeStressBalance InfoGeometry.OperatorAlgebra.CovariantPauliDiracBridge InfoGeometry.OperatorAlgebra.ClockPotentialConnection
```

Its observed error was:

```text
error: Stacks: package directory not found: /workspace/scratch/02ef46b52a97/info-geometry-lean/external_refs/Stacks
```

QA also executed the required root Gate 4 command, which exited **1**:

```bash
python3 tools/infra/opengauss_cli.py review lean/InfoGeometry/OperatorAlgebra/NoncommutativeStressBalance.lean lean/InfoGeometry/OperatorAlgebra/CovariantPauliDiracBridge.lean lean/InfoGeometry/OperatorAlgebra/ClockPotentialConnection.lean --gate GATE_4 --verify-kernel --json
```

For all three owners, the static preflight passed with zero traps, zero
`sorry`, zero `admit`, and no scope-inflation warnings. The subsequent root
build failed. The actual Gate 4 disposition is **`REJECTED`**, with
`verification_status = build_failed` and `kernel_checked = false`. The
separate focused kernel checks above do not change that root-gate disposition.
No root dependency or gate was changed to obtain acceptance.

## Accepted scope and residual debt

The accepted result consists of the precise noncommutative quadratic stress
identities, the explicit chosen potential connections and their curvature,
the fundamental regular-module split Pauli/Dirac identities, frame transport,
cyclic readouts, and the two finite matrix witnesses at their declared types.
It includes the named conservation hypotheses and preserves the frame-bracket
terms and ordered coefficient products.

It does not establish a physical Hilbert stress tensor, a full spacetime tensor
divergence, an emergent metric, a Poisson or constitutive law, a thermodynamic
state, a four-dimensional Lorentz spinor bundle, an analytic common domain
for unbounded operators, or a quantum anomaly. The supplied potential-to-
connection choices are not claimed to be unique or gauge-natural.

Root dependency availability and the root integration/publication gate remain
open. This record supplies no whole-repository build certificate, publication
authorization, or pre-push acceptance. No remote publication was performed by
QA. The source checksums and command results are a reproducible snapshot,
not a claim of immutable or externally signed storage.

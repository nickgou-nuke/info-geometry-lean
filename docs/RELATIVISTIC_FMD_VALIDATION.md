# Relativistic FMD finite-core validation

## Result and acceptance scope

**PASS: the final selected ten-module source closure and five-owner
declaration audit completed on 4 December 2026.** The final checker exited
with status zero at approximately 09:26 UTC (11:26 Europe/Sofia). Its
`result.json` records `PASS`; every recorded source SHA-256 matches the
current candidate source. The dependency-order export also passed and is
bound to the final declaration-audit hash.

This result covers the finite ring, real matrix, real Clifford, and finite
order statements described in [the contract](RELATIVISTIC_FMD_CONTRACT.md).
It is **not a whole-repository Lake build or a relativistic nuclear stability
theorem**. The root Lake attempt failed while loading the missing external
Stacks dependency; that separate integration result is recorded below.

The installed repository pre-push hook was subsequently invoked directly
for the planned new branch update. It **exited with status 1**: the root Lake
build and root declaration-audit invocation could not load Stacks, and the
separate GRH compatibility check could not clone its pinned Mathlib package
because the device had no free space. The incremental gate failed before
the full root gate was reached. No actual `git push` was attempted as part
of this local validation. The successful scoped compiler result and the
failed repository publication gate are recorded separately below.

## Provenance and environment

- Publication baseline: `e2aa23c786c63c8992e8936346ed5f7782e4e164`.
- Locally committed proof sources: `ef1e84ffb11ca32702556bb64f5ae6a7f83c4eb3`.
- Historical local baseline: `87e5362ab18b1ef228d9750405542e1558b2f66e`,
  retained as conversation provenance, not claimed as a published commit.
- Lean: `leanprover/lean4:v4.34.1`.
- Compiler output: `Lean (version 4.34.1, x86_64-unknown-linux-gnu, commit
  5045d0056413266e57c625dcd7c365b10e377c52, Release)`.
- Mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Frozen intake: `docs/intake/relativistic-fmd-20261203/source.txt`,
  28,080 bytes, SHA-256
  `d2d61e3e28d549df4f4551b768e5cd9997021359d798cb520d67f483c86cb0c5`.
- No dependency or toolchain pin was changed.

The temporary checkout and queued run from 3 December did not survive the
workspace reset. The four reviewed draft sources were recovered from the
conversation, and their recovery hashes match the recorded draft hashes.
The original intake was recovered with its recorded byte count and hash.
The fresh native checks on 4 December, rather than the earlier queued run,
provide the compiler evidence reported here.

The checker recorded the baseline repository HEAD and the complete candidate
source hashes. Validation therefore binds to the checked source snapshot,
including the task edits, rather than claiming that the unmodified baseline
commit already contained the new modules.

## Source and declaration coverage

Four new owners and one repaired existing owner were compiled with
`--owner-warnings-as-errors` and included in the complete owned-declaration
audit:

| Owner under `InfoGeometry` | Declarations | Theorem declarations |
|---|---:|---:|
| `OperatorAlgebra.FirstOrderFactorizationDefects` | 12 | 11 |
| `Geometry.RealGaussianWorldtube` | 28 | 24 |
| `OperatorAlgebra.RealGraphNormalization` | 55 | 46 |
| `Canonical.ReductiveShearCausalPosetCertificates` | 27 | 20 |
| `Clifford.SplitQ11PhaseFlip` | 43 | 32 |
| **Total** | **165** | **133** |

These are Lean declaration counts, including generated declarations; they
are not a count of independent mathematical results. The remaining 32
declarations are definitions. The four new owners account for 122 audited
declarations, including 101 theorem declarations.

The other five recompiled repository-source dependencies are
`Algebra.FiniteSpinAlgebra`, `Geometry.RealSiegelSpace`,
`Canonical.ReductiveShearCausalPoset`, `Clifford.SplitQ11`, and
`Meta.Architecture`, all under `InfoGeometry`. The baseline guard verified
their Git blobs against the publication baseline.

The five selected owner logs contain no warnings or errors. One unchanged
dependency, `Clifford.SplitQ11`, retains a deprecation warning for importing
`Mathlib.Data.Real.Basic`; its suggested replacement is
`Mathlib.Basic.Real.Basic`. The warnings-as-errors claim applies to the five
selected owners, not to an assertion that the entire dependency closure is
warning-free.

Mathlib and its packages use pinned native artifacts. The checker verifies
their Git revisions and absence of tracked source modifications, then
recompiles the complete selected repository-source closure into a separate
output directory. No source-import stub or replacement carrier is used.

## Native compiler and declaration audit

From the task checkout, the following relative-path command reproduces the
selected check using the prepared runtime:

```bash
TASK_RUNTIME=../runtime-support-20261204
TASK_VERIFICATION=../relativistic-verification
python3 tools/quality/check_operator_geometry.py \
  --repo . \
  --mathlib "$TASK_RUNTIME/mathlib" \
  --lean "$TASK_RUNTIME/lean-4.34.1-linux/bin/lean" \
  --work-dir "$TASK_VERIFICATION" \
  --base-ref e2aa23c786c63c8992e8936346ed5f7782e4e164 \
  --owner InfoGeometry.OperatorAlgebra.FirstOrderFactorizationDefects \
  --owner InfoGeometry.Geometry.RealGaussianWorldtube \
  --owner InfoGeometry.OperatorAlgebra.RealGraphNormalization \
  --owner InfoGeometry.Canonical.ReductiveShearCausalPosetCertificates \
  --owner InfoGeometry.Clifford.SplitQ11PhaseFlip \
  --incremental --owner-warnings-as-errors \
  --audit --audit-source tools/quality/RelativisticFMDDeclarationAudit.lean
python3 tools/quality/operator_geometry_dependency_order.py \
  "$TASK_VERIFICATION/declaration-audit.jsonl" \
  "$TASK_VERIFICATION/dependency-order.json"
```

The checker uses the maintained shared build lock. It snapshots and compiles
the selected sources, checks the exact compiler version, audits the requested
owner set, and verifies that the source and tooling hashes have not changed
during the run.

The final audit enumerated all 165 owned declarations and collected their
axiom dependencies transitively. Every declaration is safe and nonpartial;
no local axiom declaration was found. The complete foundational axiom union is:

```text
propext
Classical.choice
Quot.sound
```

No additional axiom, `sorryAx`, or native-decision axiom occurs in the audited
footprint. The finite antichain certificate uses `decide +kernel`, which
reduces the finite decision procedure in the Lean kernel.

The exported declaration dependency relation has 165 nodes, 329 direct
dependency edges, 200 Hasse edges, and 11 topological layers. Its
`is_dag` field is true. This relation is extracted from constants occurring
in the checked declaration types and values; it is distinct from the
stipulated twelve-node graph appearing in the intake.

## Repairs made during native verification

| Surface | Repair and scope |
|---|---|
| `RealGaussianWorldtube` | Imported the native real star-order instances, removed unused section hypotheses, and separated the field-simplification/ring tactic sequence to satisfy the owner warning gate. |
| `RealGraphNormalization` | Restricted `DecidableEq` assumptions to the declarations that use them and omitted unused `Fintype`/`DecidableEq` section assumptions locally. No linter was disabled. |
| `ReductiveShearCausalPosetCertificates` | Used `decide +kernel` for the 4096-subset certificate to avoid the elaborator reduction-depth limitation while retaining kernel reduction. |
| Existing `SplitQ11PhaseFlip` | Replaced the deprecated `LinearEquiv.ofLinear` alias with native `LinearEquiv.ofLinearMap` and added the required repository copyright/license header. |
| `check_operator_geometry.py` | Repaired the inherited unclosed `subprocess.check_output` call and made baseline checking use the selected `owners` list rather than the unrelated default `OWNERS` constant. |
| `post_build_gate.sh` | Registered the new declaration-audit file in the existing audit-tool classification and routing lists. No gate was disabled. |

The first complete scoped pass succeeded before the required PhaseFlip header
was added. The staged gate then correctly rejected that changed file's
missing header. After the header repair, the staged gate passed, and the
complete compiler/audit check was rerun against the final source hashes. The
final `result.json` pass reported above is from that rerun.

## Static gate and six heuristic findings

```bash
python3 tools/quality/semantic_vacuity_gate.py \
  --json-out ../relativistic-verification/semantic-vacuity.json --top 20 \
  lean/InfoGeometry/OperatorAlgebra/FirstOrderFactorizationDefects.lean \
  lean/InfoGeometry/Geometry/RealGaussianWorldtube.lean \
  lean/InfoGeometry/OperatorAlgebra/RealGraphNormalization.lean \
  lean/InfoGeometry/Canonical/ReductiveShearCausalPosetCertificates.lean
python3 tools/quality/proof_proxy_staged_gate.py
git diff --cached --check
```

The semantic scanner read all four selected files and reported six warnings,
zero errors, and no read failures. Its error gate passed. The staged proof
gate and whitespace check passed after the header repair.

| Declaration | Heuristic | Reviewed disposition |
|---|---|---|
| `antichain_card_le_four` | Projection of an earlier result | Extracts the bound from an actual kernel-reduced finite proof, rather than from an assumed proof field. |
| `covariance_mulVec_of_dotProduct_eq_zero` | Short simplification proof | Computes the action of the constructed full matrix under the explicit transverse-vector hypothesis. |
| `normalizedGraph_eq_fromRows` | Short simplification proof | Exposes the two actual block rows of the constructed matrix product. |
| `graphMetric_zero` | Short simplification proof | Computes the constructed metric at the zero graph. |
| `graphNormalizer_zero` | Short simplification proof | Computes the native inverse square root at the zero graph. |
| `normalizedGraph_zero` | Short simplification proof | Computes the actual embedding used by the ambient-surjectivity counterexample. |

These lexical warnings are separate from compiler warnings and do not replace
semantic review or kernel checking. No scanner rule was suppressed.

## Root Lake integration attempt

The maintained Lake wrapper was also invoked for the four new owners:

```bash
PATH=../runtime-support-20261204/lean-4.34.1-linux/bin:"$PATH" \
python3 tools/infra/run_locked_lake_build.py --wait-for-build-lock --wfail \
  InfoGeometry.OperatorAlgebra.FirstOrderFactorizationDefects \
  InfoGeometry.Geometry.RealGaussianWorldtube \
  InfoGeometry.OperatorAlgebra.RealGraphNormalization \
  InfoGeometry.Canonical.ReductiveShearCausalPosetCertificates
```

It acquired the shared lock and exited with status 1 while loading the root
workspace:

```text
error: Stacks: package directory not found: .../external_refs/Stacks
```

This is a dependency-loading failure, not a successful owner build. The
independent exact-source-closure pass is the positive compiler result for
this patch. No full root-workspace validation is claimed, and no missing
external package was replaced by a stub.

## Scoped CI preparation

The new workflow has passed independent source review, YAML parsing, and
Python AST parsing of its embedded scripts. At the time of this local
validation record, remote CI had not yet run; the PR checks provide its later
status.
It uses read-only repository permissions and explicit nonrecursive Git
fetch/checkout, avoiding cleanup of the unrelated orphan Stacks gitlink.

The workflow derives Mathlib cache seeds by traversing the five selected
owners with the checker's import parser. It preserves repository dependency
pins, checks the exact selected ten-module closure, treats owner warnings
as errors, runs the complete owned-declaration audit, and uploads scoped
source and verification evidence. It does not claim whole-repository coverage.

Its Lean 4.34.1 release archive is pinned to SHA-256
`47bf4bbd78f70c2e9670598ab7124d92b6efb7330ff33e5fbb4030f6fd72e4e4`.
An unmapped toolchain version or a checksum mismatch fails before extraction.

## Mathematical and physical boundary

The accepted mathematical surface consists of finite noncommutative ring
identities, constructed real matrix inverses and normalizers, a full real
orthogonal completion, conditional lower-bound transport, real Clifford
identities, and finite order/path certificates.

It does not supply a self-adjoint Dirac operator with specified domains,
a solution of a particular Hamiltonian's Riccati equation, an interacting
Poincare representation, Gaussian closure under arbitrary physical boosts
or nonlinear UCOM radial flows, or empirical saturation/spin-orbit results.
The lower-bound theorem takes an ambient lower bound as an explicit
hypothesis. The twelve-node graph's combinatorics are independent of the
physical interpretations attached to its node labels.

## Publication gate

The installed pre-commit hook passed for the local proof-source commit
`ef1e84ffb11ca32702556bb64f5ae6a7f83c4eb3`. Before that commit, all ten current
and staged source hashes matched the final passing source manifest.

At 09:28 UTC on 4 December 2026, the installed `.githooks/pre-push` hook was
invoked directly for the planned new-ref update. This was a local gate
invocation, not an actual `git push`. It classified the range
`e2aa23c786c63c8992e8936346ed5f7782e4e164..ef1e84ffb11ca32702556bb64f5ae6a7f83c4eb3`
using the following exact update record on standard input. The equivalent
shell invocation from the task checkout, including the pinned compiler
environment and remote arguments, is:

```bash
printf '%s\n' 'refs/heads/codex/relativistic-fmd-audit ef1e84ffb11ca32702556bb64f5ae6a7f83c4eb3 refs/heads/codex/relativistic-fmd-audit 0000000000000000000000000000000000000000' |
  PATH="$PWD/../runtime-support-20261204/lean-4.34.1-linux/bin:$PATH" \
  bash .githooks/pre-push origin \
    https://github.com/nickgou-nuke/info-geometry-lean.git
```

The observed exit status was **1**. The incremental gate recorded these
results:

| Check | Observed outcome |
|---|---|
| Locked root Lake build of the five changed owner modules | Failed while loading `external_refs/Stacks`, whose package directory is absent. |
| Axiom and debt scan of five changed owner files | Passed: five clean files and zero open `sorry`/`axiom`/`admit` gaps. |
| Semantic content audit of five selected files | Passed: zero findings. |
| Root `lake env lean` invocation of the owned declaration audit | Failed while loading the same missing Stacks package. The separate pinned exact-source audit had already passed. |
| Required native/external GRH compatibility and axiom checks | Failed during the native package's fresh Mathlib clone with `No space left on device`; the native Lean-version step consequently exited 1. |
| Tracked Lean scope audit | Passed: six Lean files, zero debt files, zero debt findings, and zero unclassified nonpackage files. |

The GRH compatibility check did not reach a successful native or external
compiler audit. No dependency pins were changed and no cache was deleted.
Because the incremental gate returned 1, the subsequent full root gate was
not reached. The local publication gate is therefore **failed**, not waived
or counted as a pass. These environmental integration blockers remain
separate from the completed ten-module kernel check and complete
five-owner axiom audit.

This record ends before any remote branch or draft PR publication. It makes
no claim that later remote CI or publication gates passed.

## Source fingerprints

### Recovered reviewed drafts

These hashes match the earlier reviewed draft snapshots, before the native
compiler repairs described above.

| File | Recovered SHA-256 |
|---|---|
| `FirstOrderFactorizationDefects.lean` | `52809c123f7764197c385e5f623131366817e652acb94fc62e454c19ed1b988a` |
| `RealGaussianWorldtube.lean` | `563c1de5300f9509359f41abf893a43455ab85b217eefa6fcba37a232a5af991` |
| `RealGraphNormalization.lean` | `c6ab9853d22f20cc68ed68b55de7c4e0eeda8852fa46a3824488580971095513` |
| `ReductiveShearCausalPosetCertificates.lean` | `31125ac516433ba8fa36657be4fcd3cbed3a3db61e43059f11b89facc011d6bb` |

### Final kernel-checked owner sources

Each value below matches both the current source file and the final passing
`result.json` record.

| Owner file | Final SHA-256 |
|---|---|
| `FirstOrderFactorizationDefects.lean` | `52809c123f7764197c385e5f623131366817e652acb94fc62e454c19ed1b988a` |
| `RealGaussianWorldtube.lean` | `866e75a88caf6db4518935205a280f888fb98e99d860d4e54e1e851e841fbab6` |
| `RealGraphNormalization.lean` | `846c633332a193384235063a51dacb2cbc6fc2ffee583968b22a6e55d9e4d22d` |
| `ReductiveShearCausalPosetCertificates.lean` | `893239b158ed69269c0ac818ad1ea5b8af34b9a16fe9cb71ba4d4ee8fc1c7035` |
| `SplitQ11PhaseFlip.lean` | `47c68ddca2f4756458ad6a412fe3f784b76d277d931f5fc66166a96d45845764` |

### Final verification evidence

The original evidence is under the adjacent `relativistic-verification`
directory. These hashes identify this completed local verification run.

| Evidence file | SHA-256 |
|---|---|
| `result.json` | `7acd692191ccbed79a2c8d4039b4119d2b3b79190311486b03ff7d0f3c13e4dd` |
| `source-manifest.json` | `9d27c2808887809bb671a51fa85a41c3d1766d08605df7d1fbd2db5a38b0725a` |
| `declaration-audit.jsonl` | `1d41214013f97d1110f88e791309092f31a3fa2262eb30de41fd901785c8a170` |
| `dependency-order.json` | `b0e479b41df9e69a1cd540e491b33faf6de0c59952f6f168cea3b6a302ba5493` |
| `semantic-vacuity.json` | `096b3468e1186dbd4a3c50eb52404ff8547ae560861a2bf8eeb0e49ccfbcc98e` |
| `root-lake-attempt.log` | `b0f938c1fc74193a166a8d873051ea7017c394026e675841e5c97e89ba8d24e1` |
| `pre-push.log` | `afc18bcf72b6cf2c4d221053134a0d2f9a87bb28a3aa2b65f4fd1697f21f6cc2` |

### Mathlib package pins checked by the verifier

| Package | Git revision |
|---|---|
| `Cli` | `e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204` |
| `LeanSearchClient` | `ddf04cf3949fa556442341e87d47f9f6e6074707` |
| `Qq` | `6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259` |
| `aesop` | `355695d523e41d0554926416cba2a2b3544fbbc9` |
| `batteries` | `f2effa3d803fda822b1f97b806c47cf2adfbcbc2` |
| `importGraph` | `e928b72544873815af278d38681b31c0293588e3` |
| `plausible` | `118aa17ee84656b8bd727fef7c458ee8c833385c` |
| `proofwidgets` | `106ff4fafc74ef4ac99d81dbf3ab399118f497a5` |

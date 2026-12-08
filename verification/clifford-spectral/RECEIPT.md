# Clifford–spectral verification receipt

## Result and scope

**Selected-surface native and static verification: PASS.**

**Ordinary root publication gate: FAIL on the recorded attempt.** The configuration issues found by that attempt were repaired and independently checked; the broader gate did not finish successfully after its GRH cache provisioning exhausted disk space.

**Final configuration elaboration and restored-file follow-up: PASS.**

The checked source closure contains **94 modules**. The baseline run freshly
compiled all **10 selected owners** with `-DwarningAsError=true` and reused
84 source-matched dependency artifacts. After a focused source repair, the final
run freshly compiled `InfoGeometry.Spectral.ConformalCutPrice` and reused 93
artifacts authenticated by the baseline native PASS receipt. This is composed
baseline and focused evidence; it is not a second fresh ten-owner build.

The final native audit covers **257 declarations: 209 theorems and 48 definitions**,
including generated/private declarations belonging to the selected owners. All
256 baseline declaration records match exactly. The sole addition is
`InfoGeometry.Spectral.ConformalCutPrice.actionMatrix_noncommuting_witness`, which
proves that the actual point-action matrices at the origin and unit timelike
basis vector do not commute in `Matrix (Fin 32) (Fin 32) ℝ`.

The audit rejects unsafe declarations, partial declarations and local axioms;
all three counts are zero. The only permitted and observed foundational axioms
are `propext`, `Classical.choice` and `Quot.sound`.

## Environment and source binding

| Input | Checked value |
|---|---|
| Source checkout HEAD during native QA | `8efca318a52af81630d62a9ec28fca414d0eb223` |
| Lean | `leanprover/lean4:v4.34.1` |
| Mathlib | `d13f23b723b8a846827a245b89c10fc7d3f11612` |
| OAI gitlink / HEAD | `3344da59991ed94f9ba711217b29c1d760badfa6` |
| Source-review SHA-256 bound by the mathematical QA run | `2fe1ffefcbccf5ef9780d2c4916d90c326e1fece6296194a8488ec13c5016bb4` |
| Final consumer source SHA-256 | `bb729f7b823c68ed1f9f8a6ced916ba9610f15a81e04f11ddd762694f05c8d8a` |
| Optimized native audit source SHA-256 | `8a641186c6711bf63e086797ebe54f64373612d1dd23e50d122a657aad8f1d80` |

The runners check the actual compiler bytes/version, pinned Mathlib dependency
revisions, OAI gitlink/HEAD/source blobs, all selected source hashes, the complete
import closure, source-review hashes, and controlled tool inputs. Inputs are
rechecked at completion. The native audit caches the imported module-name array
once; the exact equality of all 256 baseline declaration records confirms that
this optimization preserves the prior audit inventory and records.

## Static validation and repair history

The final focused sequence ran all eight recorded commands successfully:
placeholder audit; strict OpenGauss screening; strict refutation; GATE_4 source
preflight; semantic-vacuity gate; strict staged proof-proxy gate; working-tree
diff check; and staged diff check. Every command exited zero. The fresh source
preflight also reran the global staged hook. There are no final screening traps,
refutation warnings, placeholder findings or semantic-vacuity findings.

The original 94-module lexical scan was clean. The final scan rechecked the
changed consumer; the other 93 source hashes are unchanged. Static checks for
the unchanged owners are retained from the baseline evidence rather than
reported as seven fresh source reviews.

The initial static run correctly rejected the consumer under OpenGauss T16 for
missing a matching noncommutativity witness. The new theorem above closes that
finding. Its first compilation exposed an unresolved intermediate basis in
`LinearMap.toMatrix_comp`; supplying all three bases repaired that sole compiler
error. The failed run is retained separately and is not reported as PASS.

OpenGauss GATE_4 reports
`STATIC_REVIEW_PASSED_KERNEL_UNVERIFIED`, because that command was deliberately
run without `--verify-kernel`. The separately recorded native compiler run and
complete declaration audit supply the kernel evidence.

## Exact execution routes

The following paths and invocations identify the commands actually run. The selected QA
commands were serialized through `tools/build_lock.py`. The ordinary Git hook
was run after those checks, using its maintained locked compiler wrappers.
Per-compiler and per-gate argv, exit codes, log hashes and artifact hashes are
recorded in the JSON receipts.

```bash
CS_REPO=/workspace/scratch/02ef46b52a97/info-geometry-lean
CS_MATHLIB=/workspace/scratch/25004e91611b/info-geometry-lean/.lake/packages/mathlib
CS_LEAN=/workspace/scratch/25004e91611b/lean-runtime/lean-4.34.1-linux/bin/lean
CS_RUNNERS=/workspace/scratch/02ef46b52a97/candidates/clifford-spectral
CS_EVIDENCE=/workspace/scratch/02ef46b52a97/verification

python3 -u "$CS_RUNNERS/run_independent_qa.py" \
  --repo "$CS_REPO" --mathlib "$CS_MATHLIB" --lean "$CS_LEAN" \
  --work-dir "$CS_EVIDENCE/independent-native-qa" \
  --checkpoint "$CS_EVIDENCE/conformal" \
  --checkpoint "$CS_EVIDENCE/spectral" \
  --source-review "$CS_REPO/verification/clifford-spectral/source-review.json"

python3 -u "$CS_RUNNERS/run_static_qa.py"

# First focused attempt: exit 1 at the new consumer proof; no audit followed.
python3 -u "$CS_RUNNERS/run_focused_repair_qa.py" \
  --repo "$CS_REPO" --mathlib "$CS_MATHLIB" --lean "$CS_LEAN" \
  --baseline "$CS_EVIDENCE/independent-native-qa" \
  --source-review "$CS_REPO/verification/clifford-spectral/source-review.json" \
  --work-dir "$CS_EVIDENCE/independent-native-qa-repair"

# Final reviewed proof: native compiler, complete audit and provenance PASS.
python3 -u "$CS_RUNNERS/run_focused_repair_qa.py" \
  --repo "$CS_REPO" --mathlib "$CS_MATHLIB" --lean "$CS_LEAN" \
  --baseline "$CS_EVIDENCE/independent-native-qa" \
  --source-review "$CS_REPO/verification/clifford-spectral/source-review.json" \
  --work-dir "$CS_EVIDENCE/independent-native-qa-repair-2"

python3 -u "$CS_RUNNERS/run_focused_static_qa.py" \
  --repo "$CS_REPO" --qa "$CS_EVIDENCE/independent-native-qa-repair-2"
```

`verification/clifford-spectral/check.py` remains the maintained full-closure
reproduction command. **It was not executed in this composed route.**

## Evidence identities

Evidence directories are beneath
`/workspace/scratch/02ef46b52a97/verification/`.

| Evidence | SHA-256 |
|---|---|
| `independent-native-qa/native-reuse-result.json` | `278e69222fdbe9dc3c9fd7a667f89c0aa7d6cf487a1619dcdfcb98cdfbdc4426` |
| `independent-native-qa/declaration-audit.jsonl` | `56289937e426bee037ab675fdbc43652beca53eca4f8f96367553ce148c30ed6` |
| `independent-native-qa/static-gates/result.json` — initial T16 rejection | `594a48616ad77516160514698520af7d98e0af9a8f25bd72985a4bcaf1019603` |
| `independent-native-qa-repair-2/native-reuse-result.json` | `b7f0a1e0cf81ae5f8a63435daa36ec393876a152e1d804b49ed7cc8d5df34697` |
| `independent-native-qa-repair-2/declaration-audit.jsonl` | `14dc9f4262cdd4c5042dd4bb1f6490df5995dd691ccfad833d59c97ad3c8d84d` |
| `independent-native-qa-repair-2/static-gates/result.json` | `25a87bb8825ce9ec4f65f08456a58680c17c0aa06109a250191500fd5d276a54` |

The four executed runner scripts were run from `CS_RUNNERS` above; exact copies
are included in [`runners/`](runners/). These historical runners record the task
paths and baselines; use the maintained `check.py` for a fresh verification run. Their
independent source reviews are `runner-review.json`, `static-runner-review.json`
and `focused-runner-review.json` in that directory.

| Runner | SHA-256 |
|---|---|
| `run_independent_qa.py` | `410aaeac0dd3e39216dbec05f477308cb3ce90d7924c51c51a073e16881b5b9e` |
| `run_static_qa.py` | `8e7405601a83d9f265d7682ae77098ade485712753d88af8e5b29748b5ea2253` |
| `run_focused_repair_qa.py` | `fd0bce7abfc909eeda75f7a9bb47e2e25d9d08a36609c1483ea570235940c9e7` |
| `run_focused_static_qa.py` | `81d7d396f31089d35ff625238a75ec47766e99ccac1f6aba60034090ee2ab081` |

`independent-native-qa/baseline-controls/manifest.json` binds 33 preserved small
control snapshots and the pinned compiler hash, keeping the old review and
audit source recoverable after the repair.

## Ordinary gate and configuration follow-up

The normal local commit hook passed for implementation commit
`1c8c6af49e63250415d201eee928c793c14423af`. The ordinary `.githooks/pre-push`
was then invoked on that exact clean commit, comparing it with published head
`8efca318a52af81630d62a9ec28fca414d0eb223`. It returned **exit 1**.

The initial OAI mixed `Name`/`Glob` array failed configuration elaboration.
The repair makes the 28 newly registered spectral singleton globs explicit and
also makes the six pre-existing singleton entries at the tail `Glob.one`.
All 44 selected glob names, their order, roots and dependency declarations stay
unchanged. No mathematical owner changed.

The gate's semantic audit selected 28,592 Lean paths and reported zero current
findings, but returned exit 2 because one tracked compatibility symlink target
was omitted by the sparse checkout. The exact 676-byte tracked target was
materialized, and a focused semantic check passed with zero findings. This is
a checkout repair, not a mathematical-source change.

The broader GRH compatibility phase then invoked its own Mathlib cache
provisioning and ran out of disk space. The captured gate output ends during
that reported failure; the exit code, available log and unchanged dependency
pins are retained. No successful `InfoGeometry.All`, whole-OAI or GRH build is
claimed. No cache was removed. Only redundant task-owned compiled copies from
a development probe and an already failed attempt were discarded; their
receipts, sources and logs, and the successful native artifacts, were retained.

The final configuration was elaborated independently with the pinned compiler
and its installed Lake plugin, without invoking Lake dependency resolution or
cache hydration. The successful command was:

```bash
/workspace/scratch/25004e91611b/lean-runtime/lean-4.34.1-linux/bin/lean \
  -j1 \
  --plugin=/workspace/scratch/25004e91611b/lean-runtime/lean-4.34.1-linux/lib/lean/libLake_shared.so \
  --root=/workspace/scratch/02ef46b52a97/info-geometry-lean \
  -o /workspace/scratch/02ef46b52a97/verification/config-followup-final/lakefile.olean \
  /workspace/scratch/02ef46b52a97/info-geometry-lean/lakefile.lean
```

It exited **0 with an empty diagnostic log**. All **94 mathematical source
hashes** and the previous native/audit/static receipts were checked unchanged.
The final source-review hash is
`38c924aa6831af044414b986961326a8fb2dc1d306ae3e8ef2602c5a5967ec8c`;
the final Lake file hash is
`5638e4aea53f8ab3f232218f46efe832be65043950b57f176553066e89a5ff01`.
The configuration receipt hash is
`2ac15065330169e1b28771c1045d36e28b6e90f019eb642583124e3afb20daac`.

## Bundled evidence

- [Final native receipt](evidence/native-final.json) and [audit summary](evidence/audit-summary.json).
- [Complete final declaration audit](evidence/declaration-audit-final.jsonl.gz), compressed without changing its contents; its decompressed SHA-256 is listed above.
- [Final static receipt](evidence/static-final.json) and [complete static logs](evidence/static-final-logs.tar.gz).
- [Final configuration receipt](evidence/config-final.json) and [restored-file semantic log](evidence/restored-file-semantic.log).
- [Ordinary publication-gate receipt](evidence/publication-gate.json) and [available gate log](evidence/publication-gate.log.gz).
- [Native source-review snapshot](evidence/native-source-review.json), preserving the review bound by the native QA run before configuration-only changes.
- [Baseline native receipt](evidence/native-baseline.json), baseline audit, original static rejection, failed elaboration receipts, original checkpoint manifests and reviewed runner copies remain under `evidence/` and `runners/`.
- [Artifact hash inventory](evidence/MANIFEST.json) binds every bundled evidence and runner file.

For example, `gzip -dc evidence/declaration-audit-final.jsonl.gz` recovers the
complete machine-readable native audit. Generated `.olean` files and dependency
caches are not part of the source publication.

## Trust boundary and remaining gate

The initial dependency PASS checkpoints bound source hashes and compilation
policy but did not contain original output-artifact hashes. The baseline QA
therefore trusted their existing dependency outputs and recorded the exact
bytes it consumed; it did not retrospectively authenticate those bytes to the
historical checkpoint executions. The final focused run reuses artifacts whose
hashes are explicitly bound by the completed native baseline PASS.

This receipt certifies the selected source surface and composed checks described
above. It does not certify the entire repository or establish the broader
physical interpretations listed as open in the theorem contract. The ordinary root publication gate returned exit 1; its broader coverage remains
unverified. The subsequent configuration-only check does not turn that failure
into a successful root build or publication-gate certificate.

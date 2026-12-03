# Three-puncture celestial geometry: independent acceptance record

## Result

Independent native QA-A: **PASS**, exit code **0**, on frozen proof commit
`debc9d7bf34b3f1ce2a0b774d4f8b7653caf7af2`.
The complete selected closure contains **18 local modules**. This is not a
whole-repository build or a passed publication gate.

| Owner | Native audited declarations | Owner warnings |
| --- | ---: | ---: |
| `Canonical.RealCelestialPunctureLorentz` | 45 | 0 |
| `Geometry.RealMinkowskiCausalOrder` | 64 | 0 |
| `Twistor.RealPuncturedCelestialCone` | 84 | 0 |
| **Total** | **193** | **0** |

The 193 records include generated declarations: 22 definition records and
171 theorem records. No unsafe declarations, partial declarations, local
axioms, or transitive axioms outside `propext`, `Classical.choice`, and
`Quot.sound` were found. Existing imported modules emitted eight warnings;
the new owners were compiled with warnings treated as errors.

## Exact environment and execution

- Lean **4.34.1**, compiler commit
  `5045d0056413266e57c625dcd7c365b10e377c52`.
- Mathlib **`d13f23b723b8a846827a245b89c10fc7d3f11612`**.
- All eight Mathlib dependency revisions matched their pins; tracked
  dependency sources were clean.
- Fresh independent output directory, without `--incremental` or
  `--base-ref`; all 18 local source modules were compiled.
- The maintained checker acquired `/tmp/info-geometry-build.lock` and
  released it after native elaboration and the declaration audit.
- Independent before/after reconciliation matched all 18 source hashes and
  all verification-tool hashes against the frozen Git commit. All expected
  `.olean` outputs existed. No proof or checker edits were made by QA-A.

Exact command, executed from the repository root:

```bash
/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python /workspace/scratch/c234ebbea610/info-geometry-lean/tools/quality/check_operator_geometry.py --repo /workspace/scratch/c234ebbea610/info-geometry-lean --work-dir /workspace/scratch/c234ebbea610/verification/independent-celestial-qa --owner InfoGeometry.Canonical.RealCelestialPunctureLorentz --owner InfoGeometry.Geometry.RealMinkowskiCausalOrder --owner InfoGeometry.Twistor.RealPuncturedCelestialCone --mathlib /workspace/scratch/882633407e39/runtime-support-20261203/mathlib --lean /workspace/scratch/882633407e39/runtime-support-20261203/lean-4.34.1-linux/bin/lean --owner-warnings-as-errors --audit --audit-source /workspace/scratch/c234ebbea610/info-geometry-lean/tools/quality/ThreePunctureCelestialDeclarationAudit.lean
```

The absolute runtime paths describe the observed run. Reproduction elsewhere
requires the same pinned compiler and Mathlib/dependency commits at available
paths and a fresh work directory. Existing artifacts must be preserved and
compilation must remain serialized through the maintained shared lock.

## Independent semantic review

A separate A-A reviewer, with no proof-source or checker authorship, inspected
all three actual owner files and their reused owners. The accepted final
source hashes are:

| Owner | SHA256 |
| --- | --- |
| `RealCelestialPunctureLorentz` | `a4572bf56fc45b9504b846acfb55d899a5aad6a5c61109d59779ca6a2385a4b8` |
| `RealMinkowskiCausalOrder` | `a3f7145760fa10783d1adc903c74a4f9639714cca7d2c2982fd2cc0187394a26` |
| `RealPuncturedCelestialCone` | `45aa9659550f4814b69c2a73478931b3195f71a7fef1568f3ce52875ea25c36c` |

Review accepted the actual Pauli/Pfaffian provenance, real noncommuting
matrix congruences, explicit sphere inverse and puncture exclusions, native
Euclidean metric sphere, projective injection, positive homogeneous chart
uniqueness, causal partial order, and radial order reversal. Exact symbolic
matrix calculations supported source review; they were not substituted for
native proof checking.

The causal `PartialOrder` defines both `le` and `lt` explicitly. Its strict
relation includes distinct null-separated pairs and is not the timelike
chronological relation. `@[instance_reducible]` does not install a global
order instance.

The metric-sphere bridge is a subtype `Equiv`, not a bundled homeomorphism
or isometry. Positive radial injectivity and homogeneous reconstruction are
separate results. Time reflection preserves the physical angle `x/abs(t)`;
normalizing its real projective representative back to positive time gives
the antipodal direction. No bundled Spin group, loop monodromy, spherical-wave
PDE, or global independent-Segre-factor identification is asserted.

## Tooling and source gates

The existing source-closure checker had an incomplete `subprocess.check_output`
call. Its one-line repair restores `cwd=root, text=True).strip()` without
changing the baseline check. Python AST parsing passed and A-A reviewed the
diff. The custom audit copies the maintained native declaration-audit logic
and selects the three exact owners, including generated declarations.

`post_build_gate.sh` adds the exact audit basename to the existing audit
classification and routed-path alternatives. The existing locked native audit
loop executes it; no rejection condition or previous route was removed.
`bash -n` passed and A-A independently reviewed the routing change.

The tracked pre-commit proof gate passed for the implementation checkpoints.
All three owners are registered in `InfoGeometry.All`. That registration was
source-checked; `InfoGeometry.All` was not part of this native selected check.

## Publication status

**No push or pull request was created. No publication gate was run or claimed
as passed.** The branch and proof/evidence commits are local.

Read-only preflight found that the normal root Lake environment is not
provisioned. The small sparse-checkout omissions in `integrations/grh`,
`lib/InfoGeometryCore`, and `.github/workflows` have been materialized from
tracked source. Root `.lake/packages` and required external packages remain
unavailable. The root manifest includes unresolved Atlas/path provenance and
uninitialized external checkouts; these are not dependencies of the selected
18-module proof closure.

The audit-routing edit also triggers the existing GRH compatibility validator
through `verify_sources.py`. Its external lane requires Lean **4.35.0**, Mathlib
**`56a005855ea17e0b0958f73ec801ae140b0a1679`**, and GRH
**`72fead102f663d5c7a407964a13dc0cf9d977207`**, in addition to the native lane.
The preflight observed approximately **1.88 GiB** free, less than the existing
shared Mathlib checkout alone (**3.27 GiB**). No caches were deleted, pins
changed, dependency links introduced, or connector writes used to bypass
publication hooks. A provisioned independent checkout with adequate storage
is needed for those additional gates.

## Evidence files

- [Independent QA reconciliation](independent-review.json)
- [Exact command and exit status](command.json)
- [Complete native build output](run.log)
- [Checker PASS result](result.json)
- [Source, tool and dependency manifest](source-manifest.json)
- [Compiled source hashes](checked-hashes.json)
- [Observed compiler version](compiler-version.txt)
- [All native declaration and axiom records](declaration-audit.jsonl)

These files preserve the original QA outputs. The later evidence/documentation
commit does not change the checked proof or checker sources.

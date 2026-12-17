# Independent final PG / Livšic-chart / modular-impedance QA

## Decision

**ACCEPTED for the exact six-owner theorem extension and 37-module native project
closure in run 02.** The required strict staged gate now exits 0 and prints
`proof_proxy_staged_gate: ok`. No mandatory acceptance blocker remains. The
semantic-vacuity scanner's raw exit 1 and the other reviewed warnings remain
preserved; they are not relabeled as clean scanner runs.

QA-A: `/root/pg_verification_qa`, distinct from the theorem authors and the
mathematical auditor `/root/pg_mathematical_audit`. QA edited no theorem owner,
probe, pin, or repository file; staged nothing; and attempted no publication.
The six owners were read in full during run 01. The exact run-02 source diff was
then reviewed: its only mathematical change is the finite noncommuting witness.

Repository base and HEAD at verification:
`127b17b2f9279d9e0156470d5c33ff7bdb10b529`.
Branch: `feat/pg-livsic-20261215`.
Run-02 handoff SHA256:
`7dc10a321d35f29f5026fef19bf05da5ffa4603c4a4dd1b44dea29a6ce3217ae`.

## Native verification and exact coverage

The fresh installed `verification/pg-livsic/QAAudit.lean` invocation completed
with **native exit 0**. It imported exactly the **37** frozen project modules,
printed all **14** contract-level type probes, and audited **230 declarations**
owned by the six selected modules. Every audited declaration was checked for
unsafe/partial status and transitive axiom dependencies. The only foundational
axioms in the union were `propext`, `Classical.choice`, and `Quot.sound`.

The audit uses Lean's `Environment.getModuleIdxFor?` and imported module table.
It does not select declarations by namespace spelling. This matters because
the Corner owner extends the C-star namespace, while the Tomita owner declares
its mathematics under `CStarStateColimit.Native.TomitaResolventImpedance`.

| Actual owning module, under `InfoGeometry` | Native declarations audited |
|---|---:|
| `Algebra.PotapovGinzburg` | 59 |
| `Algebra.PotapovGinzburgCounterexamples` | 59 |
| `OperatorAlgebra.PotapovGinzburgCStar` | 29 |
| `OperatorAlgebra.PotapovGinzburgCorner` | 37 |
| `Analysis.PotapovGinzburgAnalytic` | 8 |
| `Canonical.TomitaResolventImpedance` | 38 |

Independent source-to-native reconciliation found **118 theorems**, **24
definitions**, **two abbreviations**, and **one named local instance**. Each of
these 145 named source declarations matched exactly one declaration in its
actual native owner. The other 85 audited declarations are generated auxiliaries.
No authored declaration was unmatched. The usual count of “118 theorems and
26 definitions” groups abbreviations with definitions; the local GNS real-inner-
product instance is separately included in the native audit.

The 14 probes cover the chart equivalence and exact inverse domains, explicit
matrix noncommutativity, the strengthened bi-expansive counterexample, automatic
denominator inversion, norm contraction, the constructed corner inverse formula,
the ordered left defect, analytic complementary families, actual modular
resolvent evaluation and range/domain equality, and impedance energy/norm bounds.

## Mathematical acceptance findings

| Owner | Source-grounded finding |
|---|---|
| Ring PG chart | The carrier is an arbitrary associative unital ring. The transform uses a certified denominator inverse on the right. Input inversion needs units for the input and numerator; complement-to-chart-inverse needs numerator and denominator units. The domain involution does not assume a unit input. |
| Finite counterexamples | The carrier is actual 2-by-2 real matrices. Units, singularity and the new noncommuting witness use explicit matrix multiplication. Expansion defects use native `Matrix.PosSemidef`. |
| C-star automatic domain | Both signed inequalities give the two Gram lower bounds. Native C-star order makes the Gram elements units; separate left and right inverses produce the padded unit without a direct-finiteness assumption. |
| Corner and left defect | The inverse is constructed by compressing the inverse of the actual padded unit. Support and corner-inverse laws are conclusions. The left sandwich uses E=P-WQ and the ordered inverse P-b e-e. |
| Analytic family | Native complex Banach-algebra inversion is applied on the numerator-unit domain. Bi-expansivity supplies those units in the C-star specialization. The analytic and differentiable statements retain their actual hypotheses. |
| Modular impedance | The variational identity constructs the adjoint-domain witness, yielding Rz in dom Delta and Delta(Rz)=z-Rz. Positivity gives the converse identity and exact range/domain equality. The bounded complex-linear impedance 2R-I is self-adjoint and contractive, with Tomita-core closability explicit. |

The updated independent mathematical audit is a source-only PASS at SHA256
`b8828afaf9ed339a4e18764e63dcfe140fd668fd0ab182c48f79d813c61c2af1`.
Its six source hashes agree with this freeze. The QA native results provide the
separate kernel/import/axiom evidence that the source-only review did not claim.

## Source gates and warning dispositions

The source scans cover the six owners and the command-only probe. The strict
staged proof gate additionally covers `InfoGeometry.All`. Independent index
checks require all 12 task files to be staged at the frozen worktree bytes;
an empty staged selection cannot masquerade as success.

| Check | Raw result | Acceptance interpretation |
|---|---|---|
| Required header and masked forbidden-code scan | All seven files pass; no code hits | PASS. Comment wording is not treated as an executable proof bypass. |
| Exact-file style checker | Zero findings in all six theorem owners | PASS for mathematical sources. |
| Probe style | Two long qualified `#check` names | Narrow nonblocking readability exception at lines 77 and 84, lengths 107 and 108. |
| Lexical vacuity linter | Exit 0 for each file, with two `empty_where` findings | The raw exit alone is not a clean certificate. Complete multiline proof terms were reviewed. |
| Semantic-vacuity gate at warning threshold | **Exit 1**, three `trivial_surface` warnings | Accepted source-reviewed findings, not a scanner PASS. |
| Strict staged proof gate | **Exit 0**, raw `proof_proxy_staged_gate: ok` | Mandatory gate PASS after the genuine matrix witness repair. |
| Staged whitespace check | Exit 0 | PASS. |

| Flagged declaration | Current location | Disposition |
|---|---|---|
| `numerator_complement` | Ring owner, line 46 | Concrete identity N(1-P,W)=D(P,W); elementary additive simplification is appropriate. |
| `denominator_complement` | Ring owner, line 50 | Concrete complementary factor identity used to transport the unit-domain condition. |
| `coe_transformUnit` | Ring owner, line 168 | Correct coercion compatibility for the constructed ordered unit quotient, with both factor-unit assumptions. |
| `numerator_W_isUnit` | Finite owner, line 99 | The next-line term supplies the explicit native unit and computed numerator value; the lexical match truncates at `:=`. |
| `tomitaImpedance_opNorm_le` | Tomita owner, line 232 | The complete following-line proof applies the native operator-norm theorem to the proved energy-derived pointwise contraction. |

The semantic JSON and the two flagged lexical logs are byte-identical to their
run-01 counterparts. The finite theorem shifted from line 93 to line 99 because
of the added witness. The two unchanged long probe commands shifted by one line.
QA reviewed the actual bodies, and the separate mathematical auditor revalidated
all five dispositions at current source hashes. Its new report is
`warning-disposition-revalidation.md`, SHA256
`9b74be6d8688a09fc37706a4f2c1c41c46e1425a5a25de67de84d340973a9306`.
The original run-01 disposition remains preserved as historical evidence.

## Source, artifact, index and environment integrity

Independent preflight and final checks agree exactly on all integrity fields
apart from capture timestamps and labels. They verify:

- All 15 frozen files and their staged blobs, including the six owners, probe,
  registry and unchanged toolchain/dependency files.
- Every source hash and successful raw compilation record in the 37-module
  closure, plus hashes and sizes of the active compiled artifacts.
- The exact static project import closure, actual native import closure, and six
  new registry imports, with no existing registry import removed.
- Frozen compiler driver/config, shared lock implementation, native runtime
  files, checker sources, dependency provenance records and private dependency
  module count of 3678.
- Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`; Lake
  `5.0.0-src+5045d00`; and Mathlib source revision
  `d13f23b723b8a846827a245b89c10fc7d3f11612`. The toolchain, Lake manifest and
  Lakefile remain byte-identical to the base commit.

The root record contains **36 successful current-task native compilations** and
**one prior exact-source dependency reuse**: `InfoGeometry.Algebra.FiniteSpinAlgebra`.
QA checked its prior successful record, current source hash, and equality of the
original and copied artifact hashes. It is not counted as newly compiled PG work.
Source SHA256:
`9007f5e058a9662df00bce7cc59df337754013c271ec26ac446e139442de1567`.
Artifact SHA256:
`bf417e1fce575f46b123cd5f049595ded4bcc1798392f5ac3fc2cc59b19100c6`.

The fresh independent check uses the user-authorized isolated native driver,
private output directory, pinned private dependency inputs and shared file lock.
The aggregate audit flags are `-j1 -M4096`. It imports the successfully compiled
exact-source artifacts without redundantly re-elaborating all six owners.
The actual per-module root commands and their individual memory/thread flags are
preserved. No Lake build or full-repository build is claimed for this QA run.

## Exact final mathematical source hashes

| Source basename | SHA256 |
|---|---|
| `PotapovGinzburg.lean` | `56a7bf056094c007a5214c91b45460ca5ab1c06e560bd512c4afceae9f43931d` |
| `PotapovGinzburgCounterexamples.lean` | `aeddbb572b5034a48ac6434d662649586b50c4649401eee32e818196b839a796` |
| `PotapovGinzburgCStar.lean` | `fe9a7837c9cb86aed68af91983103b2f4621b37f615dcf0228ecd89244836d6f` |
| `PotapovGinzburgCorner.lean` | `2be268e944a9557c5a30283016c6ffe85fb8878174af6513996cdd4a2c73d117` |
| `PotapovGinzburgAnalytic.lean` | `1ebbd93990b62eac7e4c2d4904d2b8b57d899b1e6bf288f78dabd29155531c7a` |
| `TomitaResolventImpedance.lean` | `83f2cf41ec7a8a3e012813c943954d2ad6e3cd0c6d713449247301bec793c66f` |

The final command-only probe SHA256 is
`74f93afe1ff266b43f969fdce2b95c05ed303337c1d7192c5fbda6a91fb773b3`.
`integrity-final.json` records every other frozen file and artifact digest.

## Commands and evidence

The decisive fresh native invocation was:

```bash
python3 /workspace/scratch/516c14fac7b1/native-validation/pg/isolated_compile.py \
  --log /workspace/scratch/516c14fac7b1/candidates/pg-qa-final/run-02/native-check.log \
  --check /workspace/scratch/516c14fac7b1/info-geometry-lean/verification/pg-livsic/QAAudit.lean
```

The capture utilities were invoked sequentially from the repository root:
`capture_integrity_run02.py --label before-source-gates`,
`reconcile_authored_sources_run02.py`, `capture_source_checks_run02.py`,
`capture_environment_run02.py`, and `capture_integrity_run02.py --label final`.
They reside in `/workspace/scratch/516c14fac7b1/candidates/pg-qa-final`.
`source-commands.json` preserves every underlying gate's exact argv, cwd, raw
exit, start/end timestamps and stdout/stderr path. Native invocation, result and
log files preserve the fresh audit. The acceptance JSON and evidence manifest
provide machine-readable coverage, dispositions and file hashes.

## Historical rejection and remaining scope

Run 01 remains **REJECTED for promotion** because the required staged T16 witness
was absent. Its successful native audit did not erase the failed gate. The author
added `P_mul_W_ne_W_mul_P`, independently reviewed it and compiled the current
source; run 02 then reran the aggregate native and required source/staged checks.
The new strict-gate PASS closes that blocker. The rejected run and earlier root
compilation attempts remain preserved separately.

Acceptance covers these precise statements, hypotheses and carriers. It does
not construct a general Livšic realization, spectral-zero classification,
Tomita polar decomposition, additional graph projections or a four-quadrant
grading. It does not compile the large `InfoGeometry.All` umbrella or certify
the entire repository. No upstream publication was authorized or attempted.

Root may add final validation prose and receipts as permitted by the handoff.
The mathematical sources, probe, pins and compiled artifacts covered here must
remain byte-identical; a later mathematical change needs new verification.
All QA compiler/test/gate work is complete, and the lane is returned explicitly
with the final acceptance handoff.
